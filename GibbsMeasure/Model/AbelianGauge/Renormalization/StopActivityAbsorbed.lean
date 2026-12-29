/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamConnectionDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation

/-!
# The absorbed activity of the stop: the marked domain and the absorbed bound

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms. The absorbed activity
`E^a(X; t) = 𝓔_*(X; 𝒜, 𝒞(t))` (l.18465–18470; at the tuned masses the terminal mass is `0`) is
read at the photon field `𝒜 = H^ph_*(P θ A)` of the twisted small field and the marked field
`𝒞(t) = ∑_c t_c ĉ_c` (l.17154–17159). eq:interacting-absorbed-activity (l.18481–18486) bounds its
weighted coefficient norm at `a_w = 5 h_L h_G` by `w_*^E e^{-κ d_M(X)}`, `w_*^E = e_*^{1/4-7ε}`,
on `|t|_∞ ≤ t_x` (line 1 at the radius `t_x`, ruling 381). The reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) carries this bound as
`B_hE` and the holomorphy of the coefficients on the closed polydisc of radius `t_x` as `B_hEan`.

* `AbelianGauge.prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe`: the photon field of a
  member of `Dom_k` and the marked field of several cell copies at marks `|t_c| ≤ τ` with
  `τ √h C_β < e_*^{3ε}` lie in `R̃_k × 𝔛_k` (the several-mark form of
  `prod_mem_connectionDomain_chamberPhotonField_mul_probe`).
* `AbelianGauge.referenceTail_hEan_hE_of_mem_connectionDomain`: `B_hEan` and `B_hE` at a member
  of `K_k^x` read along a holomorphic map of the marks into the connection domain on a set `D`,
  from the activity norm bound and `a ≤ h_k` (a reduction on the domain membership and the norm
  bound). The stop instance is `StopActivityCauchy`.

## References

* QED3.tex 31a47c5: l.14866–14870, l.17154–17159, l.17251–17255, l.17920–17935,
  l.18035–18039, l.18465–18486, l.13547–13550.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  CubicalCochain EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer

/-- **The photon field and the marked field of several cell copies lie in the connection domain**
(QED3.tex 31a47c5 l.14878–14880: the definition of `Dom_k` puts the photon field in `¼ R̃_k`;
l.17926–17935 with the stop clauses of the marked field l.17251–17255 at independent complex marks,
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm`): for a real field `A ∈ Dom_k` at a
charge `0 < e_* ≤ 1` with `e_* ≤ e √h`, the cell copies `ĉ_c = e⁻¹ L^{-k/2} S_c` of a smooth
two-form `β` with partials bounded by `B > 0` at an admitted placement, a finite set `F` of cells,
and complex marks with `|t_c| ≤ τ`, `τ √h C_β < e_*^{3ε}`, `C_β = 2 √h (1 + h + 3h²) B`: the pair
`(H^ph_k A, ∑_{c ∈ F} t_c ĉ_c)` lies in `R̃_k × 𝔛_k` at the thresholds `t_i(e_*)` and
`(e_*^{-1+2ε}, e_*^{-1+3ε})`. The several-mark form of
`prod_mem_connectionDomain_chamberPhotonField_mul_probe`; the separation of the copies
`2 (r + 5η/2) < n η` is a hypothesis (the frame's). -/
theorem prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe (L : ℕ) [NeZero L]
    (k N M p : ℕ) [NeZero N] (hnp : L ^ k * N = L * p) {η e B r h es ε α τ : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (he : 0 < e) (hB : 0 < B) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hsep : 2 * (r + 3 * η / 2 + η) < ((L ^ k * N : ℕ) : ℝ) * η)
    (hah : η * ((L ^ k : ℕ) : ℝ) ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * N) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l))
    (hes0 : 0 < es) (hes1 : es ≤ 1) (hesh : es ≤ e * √h) (hε : 0 ≤ ε)
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ chamberPhotonDomain L k N (L ^ k) rfl M es ε α) (hτ : 0 ≤ τ)
    (hτh : τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε))
    {t : ↥F → ℂ} (ht : ∀ c, ‖t c‖ ≤ τ) :
    (chamberPhotonField L k N rfl A, fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α (connectionThreshold es ε 1)
        (connectionThreshold es ε 2) (connectionThreshold es ε 3) (es ^ (-1 + 2 * ε))
        (es ^ (-1 + 3 * ε)) := by
  have hN0 : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN0)) hah
  obtain ⟨C, hCdef⟩ : ∃ C : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ,
      C = fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ) := ⟨_, rfl⟩
  rw [← hCdef]
  obtain ⟨-, -, hd3, -⟩ := stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he
    hN0 hB hβ hβz hB₁ hB₂ hsep hah p v 0 (ĉ 0) (hĉ 0)
  have hC : ∀ l, C l = ∑ c ∈ F, (fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0) c *
      ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * periodizedSource (fun _ ↦ L ^ k * N) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    intro l
    rw [hCdef, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [dite_eq_left u.2, hĉ, Subtype.coe_eta]
  obtain ⟨hd1, hsup⟩ := stopClauses_norm_sum_mul_periodizedSource_referenceCellForm (N := L ^ k)
    hnp hη hη1 he hN0 hB hr hτ hβ hβz hB₁ hB₂ hah v hadm F hF
    (fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0) (fun c hc ↦ by
      simp only [dite_eq_left hc]
      exact ht _) C hC
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCb0 : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := mul_pos (mul_pos (mul_pos two_pos hsh)
    (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hb : τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) < es ^ (-1 + 3 * ε) := by
    have e2 : es ^ (-1 + 3 * ε) = es ^ (3 * ε) / es := by
      rw [Real.rpow_add hes0, Real.rpow_neg_one, div_eq_mul_inv, mul_comm es⁻¹]
    rw [e2, lt_div_iff₀ hes0]
    have hX0 : 0 ≤ τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) :=
      mul_nonneg hτ (div_nonneg hCb0.le he.le)
    calc τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) * es ≤
          τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) * (e * √h) :=
          mul_le_mul_of_nonneg_left hesh hX0
      _ = τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by
          rw [mul_assoc τ (2 * √h * (1 + h + 3 * h ^ 2) * B / e) (e * √h),
            ← mul_assoc (2 * √h * (1 + h + 3 * h ^ 2) * B / e) e √h,
            div_mul_cancel₀ (2 * √h * (1 + h + 3 * h ^ 2) * B) he.ne',
            mul_comm (2 * √h * (1 + h + 3 * h ^ 2) * B) √h]
      _ < es ^ (3 * ε) := hτh
  have hb2 : es ^ (-1 + 3 * ε) ≤ es ^ (-1 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have hdiff : IsDifferenceBounded (L ^ k) (τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e))
      (τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e)) C := by
    refine ⟨fun y μ ↦ hsup ⟨y, μ⟩, fun y ν μ ↦ ?_⟩
    rw [norm_mul, Complex.norm_natCast]
    calc ((L ^ k : ℕ) : ℝ) * (((L ^ k : ℕ) : ℝ) * ‖C ⟨y + Pi.single ν 1, μ⟩ - C ⟨y, μ⟩‖) =
          ((L ^ k : ℕ) : ℝ) ^ 2 * ‖C ⟨y + Pi.single ν 1, μ⟩ - C ⟨y, μ⟩‖ := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ) ^ 2 *
          (τ * (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * (√η * (6 * B * η)))) :=
          mul_le_mul_of_nonneg_left (hd1 μ ν y) (sq_nonneg _)
      _ = τ * (((L ^ k : ℕ) : ℝ) ^ 2 * (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * (√η * (6 * B * η)))) := by
          ring
      _ ≤ τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := mul_le_mul_of_nonneg_left hd3 hτ
  have hA' : chamberPhotonField L k N rfl A ∈ gaugeDomain (ι := Fin 3) (L ^ k) N M
      ((L : ℝ) * M) α (connectionThreshold es ε 1 / 4) (connectionThreshold es ε 2 / 4)
      (connectionThreshold es ε 3 / 4) := hA
  have h4 : ∀ i : ℕ, connectionThreshold es ε i / 4 < connectionThreshold es ε i := fun i ↦ by
    linarith [connectionThreshold_pos (ε := ε) hes0 i]
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hreg⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hA'
  exact mem_connectionDomain_of_lt hreg hdiff (ha₁.trans (h4 1)) (ha₂.trans (h4 2))
    (ha₃.trans (h4 3)) (hb.trans_le hb2) hb
/-- **Witness at non-constant data** for
`prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe`: at the datum of
`exists_probeGain_stop_markedField_witness` (`L = 5`, `k = 1`, a smooth bump source, an admitted
lattice placement, the two cells `0` and `2e_0` with real weights `u_c`, `ε = 0`), the marks
`t_c = t u_c` with `t ≠ 0` and the zero real field (`zero_mem_chamberPhotonDomain`) satisfy the
hypotheses; the marked field `∑_c t_c ĉ_c = t ĉ` is not zero and the pair lies in the domain. -/
theorem prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe_witness :
    ∃ (N : ℕ) (_ : NeZero N) (es : ℝ) (F : Finset (Fin 3 → ℕ))
      (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (5 ^ 1 * N)) (Fin 3) → ℝ) (t : ↥F → ℂ),
      (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) ≠ 0 ∧
      (chamberPhotonField 5 1 N rfl 0, fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) ∈
        connectionDomain (ι := Fin 3) (5 ^ 1) N 1 (((5 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) 0
          (connectionThreshold es 0 1) (connectionThreshold es 0 2) (connectionThreshold es 0 3)
          (es ^ (-1 + 2 * (0 : ℝ))) (es ^ (-1 + 3 * (0 : ℝ))) := by
  obtain ⟨_CF, _γw, -, -, m, T, K, -, -, -, -, -, -, -, _hlev, -, g, z, η, r, B, -, hη, hr,
    hB, hg, hgz, hB1, hB2, hη1, p, v, hnp, hadm, F, u, hF, hu1, -, -, -, -, ĉs, as, es, h, Cβ, _D,
    e, t, hĉs0, ht0, hh, he, hĉs, has, hash, hes, hes1, hCβ, -, htt, -⟩ :=
    exists_probeGain_stop_markedField_witness (L := 5) ⟨2, by norm_num⟩ le_rfl 1 0 0 1 0 one_pos
  have hsep := (separations_of_admittedPlacement hnp (by norm_num) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have hL1 : (1 : ℝ) ≤ ((5 : ℕ) : ℝ) := by norm_num
  have hah : η * ((5 ^ 1 : ℕ) : ℝ) ≤ h := by
    rw [has]
    rcases hash with hash | hash <;> rw [hash]
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have has0 : 0 < as := by
    rw [← has]
    positivity
  have hes0 : 0 < es := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hesh : es ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [← has]; exact hah)) he.le
  have htt' : ‖t‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * (0 : ℝ)) := by
    rw [← hCβ]
    exact htt
  refine ⟨5 * (5 ^ m * chamberFlowSide 5 m T K 1), inferInstance, es, F,
    fun c l ↦ e⁻¹ * (√((5 ^ 1 : ℕ) : ℝ))⁻¹ * periodizedSource
      (fun _ ↦ 5 ^ 1 * (5 * (5 ^ m * chamberFlowSide 5 m T K 1))) η
        (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l),
    fun c ↦ t * (u c : ℂ), fun h0 ↦ ?_, ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, ĉs l ≠ 0 := by
      by_contra hc
      exact hĉs0 (funext fun l ↦ by_contra fun hl ↦ hc ⟨l, hl⟩)
    have h1 := congrFun h0 l
    beta_reduce at h1
    have h2 : ∑ c : ↥F, t * (u c : ℂ) * ((e⁻¹ * (√((5 ^ 1 : ℕ) : ℝ))⁻¹ * periodizedSource
        (fun _ ↦ 5 ^ 1 * (5 * (5 ^ m * chamberFlowSide 5 m T K 1))) η
          (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) =
        t * (ĉs l : ℂ) := by
      rw [hĉs l, ← Finset.sum_coe_sort F]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h2, Pi.zero_apply] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact ht0 h3
    · exact hl (by exact_mod_cast h3)
  · exact prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe 5 1
      (5 * (5 ^ m * chamberFlowSide 5 m T K 1)) 1 p hnp hη hη1 he hB hr hg hgz hB1 hB2 hsep hah v
      hadm F hF (fun c l ↦ e⁻¹ * (√((5 ^ 1 : ℕ) : ℝ))⁻¹ * periodizedSource
        (fun _ ↦ 5 ^ 1 * (5 * (5 ^ m * chamberFlowSide 5 m T K 1))) η
          (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l)) (fun _ _ ↦ rfl) hes0 hes1
      hesh le_rfl (t := fun c ↦ t * (u c : ℂ))
      (zero_mem_chamberPhotonDomain 5 1 (5 * (5 ^ m * chamberFlowSide 5 m T K 1)) (5 ^ 1) rfl 1
        hes0 0 0) (norm_nonneg t) htt' fun c ↦ by
          change ‖t * (u c : ℂ)‖ ≤ ‖t‖
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg t) (hu1 c c.2)

/-- **`B_hEan` and `B_hE` of the reference frame at a member of `K_k^x`** (QED3.tex 31a47c5
l.18035–18039 and eq:interacting-absorbed-activity l.18481–18486), a REDUCTION in the text of the
premises `B_hEan`, `B_hE` of `exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`
at `bM` the coordinate basis of the generators and the activity `E x X u = 𝓔(X; ζ x u)` of a
member `𝓔` of `K_k^x`, extended by zero. PREMISES, named first: `0 ≤ α` (the domain is open); the
maps `ζ x` of the marks are holomorphic and send a set `D` of marks into the connection domain
`R̃_k × 𝔛_k`; the activity norm of `𝓔` at the leg weights `h_k = (e^{-1/4}, e^{-1/4+ε})`, the rate
`κ` and the polymer size is at most `B ≥ 0`; the weight `a ≥ 0` is at most both leg weights.
CONCLUSION: on `D` every coefficient of `E x X` is holomorphic and `‖E x X u‖_a ≤ B e^{-κ d(X)}`:
at `D` the closed polydisc of radius `t_x` these are `B_hEan` and `B_hE` (`w^E = B`, `κ_V = κ`,
`d_M = d`); at an open polydisc of a larger radius the first feeds the Cauchy premises. -/
theorem referenceTail_hEan_hE_of_mem_connectionDomain {n N M K : ℕ} [NeZero n] [NeZero N]
    [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (hα : 0 ≤ α) (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀)
    {Θ C : Type*} [Finite C] (Ω : Set Θ)
    (ζ : Θ → (C → ℂ) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ))
    (𝒳 : Θ → Finset (Finset (Fin 3 → ZMod K))) {D : Set (C → ℂ)} {B a : ℝ}
    (hζd : ∀ x ∈ Ω, Differentiable ℂ (ζ x))
    (hζ : ∀ x ∈ Ω, ∀ u ∈ D,
      ζ x u ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
    (hB : 0 ≤ B)
    (hnorm : activityNorm (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K)
        (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔.1.1) ≤ ENNReal.ofReal B)
    (ha0 : 0 ≤ a) (ha1 : a ≤ e ^ (-1 / 4 : ℝ)) (ha2 : a ≤ e ^ (-1 / 4 + ε)) :
    let bM := Pi.basisFun ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let E : Θ → Finset (Fin 3 → ZMod K) → (C → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      fun x X u ↦ extendFamily _ 𝓔.1.1 X (ζ x u)
    (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        D) ∧
      ∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ u ∈ D,
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          B * Real.exp (-(κ * size K X)) := by
  intro bM E
  have : Fintype C := Fintype.ofFinite C
  have han := (mem_holomorphicActivitySpace.1 𝓔.1.2).1
  rw [(isOpen_connectionDomain hα).interior_eq] at han
  have hle := (activityNorm_le_iff hB).1 hnorm
  refine ⟨fun x hx X _ S ↦ ?_, fun x hx X _ u hu ↦ ?_⟩
  · exact (han X S).comp (hζd x hx).differentiableOn fun u hu ↦ hζ x hx u hu
  · refine (ExteriorAlgebra.weightedCoeffNorm_mono (fun _ ↦ ha0)
      (w' := fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) (fun g ↦ ?_)
      _).trans ?_
    · change a ≤ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1
      rcases (ofLex g).1 with ξ | ξ
      · exact ha1
      · exact ha2
    · have h := hle X (ζ x u) (hζ x hx u hu)
      rw [neg_mul] at h
      exact h
end AbelianGauge

/-- info: 'AbelianGauge.prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe

/-- info: 'AbelianGauge.prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe_witness

/-- info: 'AbelianGauge.referenceTail_hEan_hE_of_mem_connectionDomain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hEan_hE_of_mem_connectionDomain
