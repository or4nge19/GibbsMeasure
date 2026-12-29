/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantCurlNorm
public import GibbsMeasure.Model.LatticeGauge.TorusFrame
public import GibbsMeasure.Model.LatticeGauge.TowerMajorant
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# The one-step majorant in the covariant curl-aware norm

**The one-step bounds** (M1, `exists_covariant_step_bounds`): on every torus `(ℤ/LN)^ι` with
`2 (2 (d + 2) L + 4) < L N`, at every background `W` with plaquettes within `a₀ < ρ` of `1`, the
linearised average `q(W)` maps the fields with `‖Y(l)‖ ≤ r σ` and covariant curls
`‖h^W_{∂p}(Y)‖ ≤ r σ²` to fields with `‖q(W) Y (c)‖ ≤ (1 + C_S σ / L) r (L σ) + C a₀ r σ` and
covariant curls at the averaged background `‖h^{M(W)}_{∂P}(q(W) Y)‖ ≤ r (L σ)² + C a₀ r σ`, with
`C`, `ρ` depending on `d`, `L` and `A` only: in the covariant curl-aware norm
(`covariantCurlScaling`) the defect is `1 + C_S σ / L + C a₀ / σ`, of order `σ` for `a₀ = O(σ²)`.

Every coarse link and plaquette is read in its local frame (`torusFrame`), where the background
is within `O(a₀)` of `1` on a box of radius `2 (d + 2) L + 4`:

* `norm_unitaryConj_covPathSum_sub_le`, `norm_covariantCurlC_sub_curlC_le_of_links`: if the four
  links of a plaquette are within `ε` of `1`, `‖h^V_{∂p}(Z) - curl Z(p)‖ ≤ 32 ε sup ‖Z‖`;
* `norm_blockAverage_sub_one_le`: if the loops and the straight path of a double-contour average
  are within `ε` of `1`, so is the average, within `(π/2 + 1) ε`;
* `norm_curlC_frameConjC_le`, `norm_curlC_frameConjInv_le`: in the frame the curl of `Ad(u) Y` is
  the covariant curl of `Y` up to `O(a₀) η`;
* `covariant_block_bounds`, `covariant_link_bound`, `covariant_curl_bound`: the comparison with the
  flat average (`exists_norm_stepAverageDeriv_sub_linearAverageC_le`), W94's Stokes bound and curl
  average in the frame, read back by gauge covariance (`coe_stepAverageDeriv_frame`,
  `covariantCurlC_gaugeTransform`, `torusBlockAverageMap_gaugeTransform`).
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The covariant curl near the flat field -/

section NearOne

variable [AddCommGroup X] (e : ι → X) (V : LatticeLink X ι → unitary A)

/-- **The covariant transport near the flat field**, for `A`-valued fields: if the transports
`V' V(w|_k)` along the prefixes of `w` are within `ε` of `1`, `Ad(V') h^V_w(Z)` is within
`2 |w| ε η` of the flat transport for values of norm at most `η` on the links of `w`. -/
theorem norm_unitaryConj_covPathSum_sub_le_of_pathLinks
    (h : LatticeLink X ι → A) {ε η : ℝ} (w : List (ι × Bool)) :
    ∀ (x : X) (V' : unitary A),
      (∀ l ∈ pathLinks e x w, ‖h l‖ ≤ η) →
      (∀ k ≤ w.length, ‖((V' * pathHolonomy e V x (w.take k) : unitary A) : A) - 1‖ ≤ ε) →
      ‖unitaryConj V' (covPathSum e V h x w) -
          covPathSum e (1 : LatticeLink X ι → unitary A) h x w‖ ≤ 2 * w.length * ε * η := by
  induction w with
  | nil =>
    intro x V' _ _
    simp
  | cons s w ih =>
    intro x V' hh hV
    have hc1 (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    have hη : 0 ≤ η := (norm_nonneg _).trans
      (hh (stepLink e x s) (by simp only [pathLinks_cons, List.mem_cons, true_or]))
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hV 0 (Nat.zero_le _))
    have htail := ih (stepTarget e x s) (V' * stepTransport e V x s)
      (fun l hl ↦ hh l (by simp only [pathLinks_cons, List.mem_cons]; exact Or.inr hl))
      fun k hk ↦ by
        have h := hV (k + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.take_succ_cons, pathHolonomy_cons, mul_assoc] using h
    have hhead : ‖unitaryConj V' (covStepGen e V h x s) -
        covStepGen e (1 : LatticeLink X ι → unitary A) h x s‖ ≤ 2 * ε * η := by
      obtain ⟨μ, _ | _⟩ := s
      · have hV1 := hV 1 (by simp)
        simp only [List.take_succ_cons, List.take_zero, pathHolonomy_cons, pathHolonomy_nil,
          mul_one, stepTransport, Bool.false_eq_true, ↓reduceIte] at hV1
        simp only [covStepGen_unitary, Bool.false_eq_true, ↓reduceIte]
        rw [map_neg, ← unitaryConj_mul_apply, Pi.one_apply, inv_one, hc1, neg_sub_neg,
          norm_sub_rev]
        refine (norm_unitaryConj_sub_le _ _).trans ?_
        have := mul_le_mul hV1
          (hh ⟨x - e μ, μ⟩ (by simp [pathLinks_cons, stepLink])) (norm_nonneg _) hε
        nlinarith
      · have hV0 := hV 0 (Nat.zero_le _)
        simp only [List.take_zero, pathHolonomy_nil, mul_one] at hV0
        change ‖unitaryConj V' (h ⟨x, μ⟩) - h ⟨x, μ⟩‖ ≤ 2 * ε * η
        refine (norm_unitaryConj_sub_le _ _).trans ?_
        have := mul_le_mul hV0
          (hh ⟨x, μ⟩ (by simp [pathLinks_cons, stepLink])) (norm_nonneg _) hε
        nlinarith
    rw [covPathSum_cons, covPathSum_cons, h1, hc1, map_add, ← unitaryConj_mul_apply]
    calc ‖unitaryConj V' (covStepGen e V h x s) +
          unitaryConj (V' * stepTransport e V x s) (covPathSum e V h (stepTarget e x s) w) -
          (covStepGen e (1 : LatticeLink X ι → unitary A) h x s +
            covPathSum e (1 : LatticeLink X ι → unitary A) h (stepTarget e x s) w)‖
        ≤ ‖unitaryConj V' (covStepGen e V h x s) -
            covStepGen e (1 : LatticeLink X ι → unitary A) h x s‖ +
          ‖unitaryConj (V' * stepTransport e V x s)
            (covPathSum e V h (stepTarget e x s) w) -
              covPathSum e (1 : LatticeLink X ι → unitary A) h (stepTarget e x s) w‖ := by
          rw [add_sub_add_comm]
          exact norm_add_le _ _
      _ ≤ 2 * ε * η + 2 * w.length * ε * η := add_le_add hhead htail
      _ = 2 * (s :: w).length * ε * η := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- **The covariant transport near the flat field**, for `A`-valued fields: if the transports
`V' V(w|_k)` along the prefixes of `w` are within `ε` of `1`, `Ad(V') h^V_w(Z)` is within
`2 |w| ε η` of the flat transport for `‖Z‖ ≤ η`. -/
theorem norm_unitaryConj_covPathSum_sub_le (h : LatticeLink X ι → A) {ε η : ℝ}
    (hh : ∀ l, ‖h l‖ ≤ η) (w : List (ι × Bool)) :
    ∀ (x : X) (V' : unitary A),
      (∀ k ≤ w.length, ‖((V' * pathHolonomy e V x (w.take k) : unitary A) : A) - 1‖ ≤ ε) →
      ‖unitaryConj V' (covPathSum e V h x w) -
          covPathSum e (1 : LatticeLink X ι → unitary A) h x w‖ ≤ 2 * w.length * ε * η := by
  intro x V' hV
  exact norm_unitaryConj_covPathSum_sub_le_of_pathLinks e V h w x V'
    (fun l _ ↦ hh l) hV

variable [LinearOrder ι]

/-- The holonomy curl differs from the flat curl by at most `32 ε η`, using only
link smallness and field values on the four boundary links. -/
theorem norm_covariantCurlC_sub_curlC_le_of_pathLinks (h : LatticeLink X ι → A) {ε η : ℝ}
    (p : LatticePlaquette X ι)
    (hh : ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖h l‖ ≤ η)
    (h₁ : ‖((V ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₂ : ‖((V ⟨p.site + e p.dir1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₃ : ‖((V ⟨p.site + e p.dir2, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₄ : ‖((V ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε) :
    ‖covariantCurlC e V h p - curlC e h p‖ ≤ 32 * ε * η := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h₁
  have hlinks : ∀ l ∈ pathLinks e p.site (plaquetteWord p),
      ‖((V l : unitary A) : A) - 1‖ ≤ ε := by
    intro l hl
    simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
      Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · convert h₃ using 5
      abel_nf
    · convert h₄ using 5
      abel_nf
  have hpre : ∀ k ≤ (plaquetteWord p).length,
      ‖((1 * pathHolonomy e V p.site ((plaquetteWord p).take k) : unitary A) : A) - 1‖ ≤
        4 * ε := by
    intro k hk
    rw [one_mul]
    refine (norm_pathHolonomy_sub_one_le fun l hl ↦ hlinks l (by
      rw [pathLinks_take] at hl
      exact List.mem_of_mem_take hl)).trans ?_
    have hlen : ((((plaquetteWord p).take k).length : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast (List.length_take_le' k _).trans (by simp [plaquetteWord])
    nlinarith
  have hc1 (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
  have hcmp := norm_unitaryConj_covPathSum_sub_le_of_pathLinks e V h
    (plaquetteWord p) p.site 1 hh hpre
  rw [hc1, show (plaquetteWord p).length = 4 from rfl] at hcmp
  rw [← covariantCurlC_one (Γ := unitary A) e h p]
  calc _ ≤ 2 * ((4 : ℕ) : ℝ) * (4 * ε) * η := hcmp
    _ = 32 * ε * η := by push_cast; ring

/-- **The covariant curl near the flat field**: if the four links of the plaquette are within `ε`
of `1`, `‖h^V_{∂p}(Z) - curl Z(p)‖ ≤ 32 ε η` for `‖Z‖ ≤ η`. -/
theorem norm_covariantCurlC_sub_curlC_le_of_links (h : LatticeLink X ι → A) {ε η : ℝ}
    (hh : ∀ l, ‖h l‖ ≤ η) (p : LatticePlaquette X ι)
    (h₁ : ‖((V ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₂ : ‖((V ⟨p.site + e p.dir1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₃ : ‖((V ⟨p.site + e p.dir2, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₄ : ‖((V ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε) :
    ‖covariantCurlC e V h p - curlC e h p‖ ≤ 32 * ε * η := by
  exact norm_covariantCurlC_sub_curlC_le_of_pathLinks e V h p
    (fun l _ ↦ hh l) h₁ h₂ h₃ h₄


/-- A continuous linear change of coefficients carries the gauge-transformed holonomy
curl bound to the flat cubical differential. Only boundary values of the field are used. -/
theorem norm_coboundary_map_frameConjC_le_of_links
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : A →L[ℝ] E) (g : X → unitary A) (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) {ε η ζ : ℝ}
    (hh : ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖h l‖ ≤ η)
    (hc : ‖covariantCurlC e V h p‖ ≤ ζ)
    (h₁ : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e) g V
      ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₂ : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e) g V
      ⟨p.site + e p.dir1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₃ : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e) g V
      ⟨p.site + e p.dir2, p.dir1⟩ : unitary A) : A) - 1‖ ≤ ε)
    (h₄ : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e) g V
      ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ ε) :
    ‖CubicalCochain.coboundary e 1
      (fun c ↦ f (frameConjC g h (LatticeLink.equivCubicalCell.symm c)))
        p.equivCubicalCell‖ ≤ ‖f‖ * (ζ + 32 * ε * η) := by
  have hcmp := norm_covariantCurlC_sub_curlC_le_of_pathLinks e
    (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) (frameConjC g h) p
    (fun l hl ↦ by rw [frameConjC_apply, norm_unitaryConj_apply]; exact hh l hl)
    h₁ h₂ h₃ h₄
  have hcurl : ‖covariantCurlC e
      (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) (frameConjC g h) p‖ ≤ ζ := by
    rw [covariantCurlC_gaugeTransform, norm_unitaryConj_apply]
    exact hc
  have hflat : ‖curlC e (frameConjC g h) p‖ ≤ ζ + 32 * ε * η := by
    have htri := norm_add_le (covariantCurlC e
      (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) (frameConjC g h) p)
      (curlC e (frameConjC g h) p - covariantCurlC e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) (frameConjC g h) p)
    rw [← add_sub_assoc, add_sub_cancel_left, norm_sub_rev] at htri
    exact htri.trans (add_le_add hcurl hcmp)
  have hmap := congrFun (CubicalCochain.coboundary_map_linearMap (e := e)
    f.toLinearMap (frameConjC g h ∘ LatticeLink.equivCubicalCell.symm)) p.equivCubicalCell
  change ‖CubicalCochain.coboundary e 1
    (fun c ↦ f.toLinearMap ((frameConjC g h ∘ LatticeLink.equivCubicalCell.symm) c))
      p.equivCubicalCell‖ ≤ _
  rw [hmap]
  change ‖f (curlC e (frameConjC g h) p)‖ ≤ _
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hflat (norm_nonneg _))

end NearOne

/-! ### The double-contour average near the flat field -/

section Average

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X)

/-- **The double-contour average near the flat field**: if its loops and its straight path are
within `ε` of `1`, the average is within `(π / 2 + 1) ε` of `1`. -/
theorem norm_blockAverage_sub_one_le {L : ℕ} (hL : 0 < L) (V : LatticeLink X ι → unitary A)
    (y : X) (μ : ι) {ε : ℝ}
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) :
      unitary A) : A) - 1‖ ≤ ε)
    (hstr : ‖((pathHolonomy e V y (List.replicate L (μ, true)) : unitary A) : A) - 1‖ ≤ ε) :
    ‖((blockAverage e L V y μ : unitary A) : A) - 1‖ ≤ (Real.pi / 2 + 1) * ε := by
  rw [blockAverage_eq_expUnitary_sum]
  set g : selfAdjoint A := ∑ t ∈ loopIndex L, loopWeight L t •
    Unitary.argSelfAdjoint (pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2)) with hgdef
  have hg : ‖g‖ ≤ Real.pi / 2 * ε := by
    calc ‖g‖ ≤ ∑ t ∈ loopIndex L, ‖loopWeight L t •
          Unitary.argSelfAdjoint (pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ loopIndex L, loopWeight L t * (Real.pi / 2 * ε) := sum_le_sum fun t ht ↦ by
          rw [norm_smul, Real.norm_of_nonneg (loopWeight_pos hL t).le]
          refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
          exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
            (mul_le_mul_of_nonneg_left (hloops t ht) (by positivity))
      _ = Real.pi / 2 * ε := by rw [← sum_mul, sum_loopWeight hL, one_mul]
  have h := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (selfAdjoint.expUnitary g)
    (pathHolonomy e V y (List.replicate L (μ, true))) 1
  simp only [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h
  calc _ ≤ _ := h
    _ ≤ Real.pi / 2 * ε + ε := add_le_add ((Unitary.norm_expUnitary_sub_one_le g).trans hg) hstr
    _ = _ := by ring

end Average

/-! ### Local frames at the scale of a step -/

section Frame

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] {M : ℕ}
  [NeZero M]

variable (W : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M) (R : ℕ)

/-- **The flat curl in the local frame**: for a plaquette whose lifted site lies strictly inside the
box of the frame, the curl of `Ad(u) Z` is within `32 K₀ δ η` of the covariant curl of `Z`,
`K₀ = (2 R' + 1)²`. -/
theorem norm_curlC_frameConjC_le (hM : 2 * R < M) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (h : LatticeLink (ι → ZMod M) ι → A) (hh : ∀ l, ‖h l‖ ≤ η) {z : ι → ℤ}
    (hz : ∀ ν, frameBoxLow y R ν + 1 ≤ z ν ∧ z ν + 1 ≤ frameBoxHigh y R ν) {μ ν : ι}
    (hμν : μ < ν) :
    ‖curlC (Pi.single · 1) (frameConjC (torusFrame W y R) h) ⟨ZMod.torusCast M z, μ, ν, hμν⟩‖ ≤
      ‖covariantCurlC (Pi.single · 1) W h ⟨ZMod.torusCast M z, μ, ν, hμν⟩‖ +
        32 * (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ) * η := by
  set u := torusFrame W y R with hudef
  set p : LatticePlaquette (ι → ZMod M) ι := ⟨ZMod.torusCast M z, μ, ν, hμν⟩ with hp
  have hmem (v : ι → ℤ) (hv : ∀ κ, 0 ≤ v κ ∧ v κ ≤ 1) :
      z + v ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R) := fun κ ↦ by
    have := hz κ
    have := hv κ
    simp only [Pi.add_apply]
    constructor <;> omega
  have hsingle (κ : ι) : ∀ κ', 0 ≤ (Pi.single κ (1 : ℤ) : ι → ℤ) κ' ∧
      (Pi.single κ (1 : ℤ) : ι → ℤ) κ' ≤ 1 := fun κ' ↦ by
    by_cases h' : κ' = κ <;> simp [h']
  have hz0 : z ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R) := by
    simpa using hmem 0 fun _ ↦ by simp
  have hlink (z' : ι → ℤ) (κ : ι) (h1 : z' ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R))
      (h2 : z' + Pi.single κ 1 ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) :
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W
        ⟨ZMod.torusCast M z', κ⟩ : unitary A) : A) - 1‖ ≤
          ((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ :=
    norm_gaugeTransform_torusFrame_sub_one_le W y R hM hδ (fun p _ ↦ hW p) (l := ⟨z', κ⟩) h1 h2
  have hcast (κ : ι) :
      ZMod.torusCast M z + Pi.single κ 1 = ZMod.torusCast M (z + Pi.single κ 1) := by
    rw [map_add, ZMod.torusCast_single]
  have hμ₁ := hmem (Pi.single μ 1) (hsingle μ)
  have hν₁ := hmem (Pi.single ν 1) (hsingle ν)
  have hμν₁ : z + Pi.single μ 1 + Pi.single ν 1 ∈
      integerBox (frameBoxLow y R) (frameBoxHigh y R) := by
    rw [add_assoc]
    refine hmem _ fun κ ↦ ?_
    have hne : μ ≠ ν := hμν.ne
    by_cases h1 : κ = μ
    · subst h1; simp [hne]
    · by_cases h2 : κ = ν
      · subst h2; simp [Ne.symm hne]
      · simp [h1, h2]
  have hνμ₁ : z + Pi.single ν 1 + Pi.single μ 1 ∈
      integerBox (frameBoxLow y R) (frameBoxHigh y R) := by
    rwa [add_right_comm]
  have hcmp := norm_covariantCurlC_sub_curlC_le_of_links (Pi.single · 1)
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
    (frameConjC u h) (η := η) (fun l ↦ by rw [frameConjC_apply, norm_unitaryConj_apply]; exact hh l)
    p (hlink z μ hz0 hμ₁) (by rw [hcast]; exact hlink _ ν hμ₁ hμν₁)
    (by rw [hcast]; exact hlink _ μ hν₁ hνμ₁) (hlink z ν hz0 hν₁)
  rw [covariantCurlC_gaugeTransform, norm_sub_rev] at hcmp
  have h1 := norm_le_insert' (curlC (Pi.single · 1) (frameConjC u h) p)
    (unitaryConj (u p.site) (covariantCurlC (Pi.single · 1) W h p))
  rw [norm_unitaryConj_apply] at h1
  linarith

/-- **The transports in the local frame along a path inside its box**, from the plaquettes of the
box only. -/
theorem norm_pathHolonomy_torusFrame_le (hM : 2 * R < M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod M) ι, (∀ ν, |(p.site ν - y ν).valMinAbs| ≤ R) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    {z : ι → ℤ} {w : List (ι × Bool)} {n : ℕ} (hn : w.length ≤ n)
    (hz : ∀ ν, frameBoxLow y R ν + n ≤ z ν ∧ z ν + n ≤ frameBoxHigh y R ν) (k : ℕ) :
    ‖((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W)
        (ZMod.torusCast M z) (w.take k) : unitary A) : A) - 1‖ ≤
      n * (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ) := by
  have hK : 0 ≤ ((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ := by positivity
  refine (norm_pathHolonomy_gaugeTransform_torusFrame_sub_one_le W y R hM hδ hW
    (w := w.take k) fun j _ ↦ ?_).trans ?_
  · refine pathEnd_take_mem_integerBox (fun ν ↦ ?_) j
    have := hz ν
    have h' : (((w.take k).length : ℕ) : ℤ) ≤ n := by
      exact_mod_cast (List.length_take_le' k w).trans hn
    constructor <;> omega
  · have : (((w.take k).length : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (List.length_take_le' k w).trans hn
    exact mul_le_mul_of_nonneg_right this hK

end Frame

/-! ### The one-step bounds in the covariant norm -/

section Step

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A]

variable (ι) in
/-- The radius `2 (d + 2) L + 4` of the local frames of one averaging step. -/
def stepFrameRadius (L : ℕ) : ℕ := 2 * (Fintype.card ι + 2) * L + 4

omit [Nonempty ι] in
/-- The words of the double-contour average have length at most `2 (d + 1) L`. -/
theorem length_blockLoopWord_le_of_mem {L : ℕ} {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)}
    (ht : t ∈ loopIndex L) (μ : ι) :
    (blockLoopWord L μ t.2.1 t.2.2).length ≤ 2 * (Fintype.card ι + 1) * L := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have h₁ := length_le_of_mem_contourFamily hn hΓ
  have h₂ := length_le_of_mem_contourFamily hn hΓ'
  rw [length_blockLoopWord]
  nlinarith

/-- **The prefix bounds of the double-contour words in a local frame**: from the image of a lift
`zc` with margin `2 (d + 1) L` in the box of the frame, the transports along the prefixes of the
loops and of the straight path are within `2 (d + 1) L K₀ δ` of `1`, if the plaquettes of the box
(within `R` of `y` in every direction) are within `δ` of `1`. -/
theorem torusFrame_blockWord_bounds {L M : ℕ} [NeZero L] [NeZero M]
    (W : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M) (R : ℕ) (hM : 2 * R < M)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod M) ι, (∀ ν, |(p.site ν - y ν).valMinAbs| ≤ R) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    {zc : ι → ℤ} (hzc : ∀ ν, frameBoxLow y R ν + (2 * (Fintype.card ι + 1) * L : ℕ) ≤ zc ν ∧
      zc ν + (2 * (Fintype.card ι + 1) * L : ℕ) ≤ frameBoxHigh y R ν) (μ : ι) :
    (∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L μ t.2.1 t.2.2).length,
      ‖((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W)
        (ZMod.torusCast M zc) ((blockLoopWord L μ t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤
        (2 * (Fintype.card ι + 1) * L : ℕ) *
          (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ)) ∧
    ∀ k ≤ L, ‖((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W)
        (ZMod.torusCast M zc) ((List.replicate L (μ, true)).take k) : unitary A) : A) - 1‖ ≤
        (2 * (Fintype.card ι + 1) * L : ℕ) *
          (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ) := by
  refine ⟨fun t ht k _ ↦ norm_pathHolonomy_torusFrame_le W y R hM hδ hW
    (length_blockLoopWord_le_of_mem ht μ) hzc k,
    fun k _ ↦ norm_pathHolonomy_torusFrame_le W y R hM hδ hW
    ?_ hzc k⟩
  rw [List.length_replicate]
  nlinarith


/-- **The curl of the field in a local frame, near the centre of the frame**: for a plaquette
whose lifted site is within `D < R` of the lift of `y`, the curl of `Ad(u) Y` is within
`32 K₀ a₀ η` of the covariant curl of `Y`. -/
theorem norm_curlC_frameConjInv_le {M : ℕ} [NeZero M]
    (W : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M) (R : ℕ) (hM : 2 * R < M)
    {a₀ η : ℝ} (ha₀ : 0 ≤ a₀)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) (hl : ∀ l, ‖(Y l : A)‖ ≤ η)
    (z : ι → ℤ) (D : ℕ) (hDR : (D : ℤ) + 1 ≤ R) (hz : ∀ κ, |z κ - (y κ).valMinAbs| ≤ D)
    {μ ν : ι} (hμν : μ < ν) :
    ‖curlC (Pi.single · 1) (fun l ↦ (frameConjInv (fun x ↦ (torusFrame W y R x)⁻¹) Y l : A))
        ⟨ZMod.torusCast M z, μ, ν, hμν⟩‖ ≤
      ‖covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) ⟨ZMod.torusCast M z, μ, ν, hμν⟩‖ +
        32 * (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * a₀) * η := by
  have hfun : (fun l ↦ (frameConjInv (fun x ↦ (torusFrame W y R x)⁻¹) Y l : A)) =
      frameConjC (torusFrame W y R) (fun l ↦ (Y l : A)) := funext fun l ↦ by
    rw [coe_frameConjInv_apply, inv_inv, frameConjC_apply, unitaryConj_apply]
  rw [hfun]
  refine norm_curlC_frameConjC_le W y R hM ha₀ hW _ hl (fun κ ↦ ?_) hμν
  have := hz κ
  rw [abs_le] at this
  simp only [frameBoxLow, frameBoxHigh]
  constructor <;> omega

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- The sites of the `L × L` squares of the curl average are within `3 L` of the block centre. -/
theorem abs_blockSquare_le [Fintype ι] [DecidableEq ι] {L : ℕ} {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {s t : ℕ} (hs : s < L) (ht : t < L) (μ ν κ : ι) :
    |((∑ κ', n κ' • (Pi.single κ' (1 : ℤ) : ι → ℤ) + s • (Pi.single μ (1 : ℤ) : ι → ℤ) +
      t • (Pi.single ν (1 : ℤ) : ι → ℤ) : ι → ℤ) κ)| ≤ ((3 * L : ℕ) : ℤ) := by
  rw [mem_blockOffsets] at hn
  have hsum : (∑ κ', n κ' • (Pi.single κ' (1 : ℤ) : ι → ℤ)) κ = n κ := by
    simp [Finset.sum_apply, Pi.single_apply]
  have hnκ := hn κ
  have hL2 : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
  simp only [Pi.add_apply, hsum]
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  have hsμ : (s : ℤ) * (Pi.single μ (1 : ℤ) : ι → ℤ) κ ≤ s ∧
      0 ≤ (s : ℤ) * (Pi.single μ (1 : ℤ) : ι → ℤ) κ := by
    by_cases h : κ = μ <;> simp [h]
  have htν : (t : ℤ) * (Pi.single ν (1 : ℤ) : ι → ℤ) κ ≤ t ∧
      0 ≤ (t : ℤ) * (Pi.single ν (1 : ℤ) : ι → ℤ) κ := by
    by_cases h : κ = ν <;> simp [h]
  rw [abs_le]
  push_cast
  constructor <;> omega

omit [LinearOrder ι] [Nonempty ι] in
/-- The sites of the squares of the curl average, lifted. -/
theorem torusCast_blockSquare [DecidableEq ι] {M : ℕ} (y : ι → ZMod M) (n : ι → ℤ) (s t : ℕ)
    (μ ν : ι) :
    ZMod.torusCast M ((fun κ ↦ (y κ).valMinAbs) + (∑ κ', n κ' • (Pi.single κ' (1 : ℤ) : ι → ℤ) +
      s • Pi.single μ (1 : ℤ) + t • Pi.single ν (1 : ℤ))) =
      y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1 := by
  have h₁ : ZMod.torusCast M (∑ κ', n κ' • (Pi.single κ' (1 : ℤ) : ι → ℤ)) =
      ∑ κ, n κ • Pi.single κ (1 : ZMod M) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [map_zsmul, ZMod.torusCast_single]
  rw [map_add, map_add, map_add, ZMod.torusCast_valMinAbs, h₁, map_nsmul, map_nsmul,
    ZMod.torusCast_single, ZMod.torusCast_single]
  abel

omit [Nonempty ι] in
/-- **Gauge covariance of the linearised average in a frame**, read on the transformed field
`Ad(u) Y`: `q(u · W) (Ad(u) Y) (c) = Ad(u(y_c)) q(W) Y (c)`, where the coordinates of `c` of `W`
and of `u · W` are differentiable. Only the coordinates of `c` are read. -/
theorem coe_stepAverageDeriv_frame {L N : ℕ} [NeZero L] [NeZero N]
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (u : (ι → ZMod (L * N)) → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) (hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L N W Y c) 0)
    (hW' : DifferentiableAt ℝ (fun Y ↦ stepCoord L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
    (stepAverageDeriv L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
        (frameConjInv (fun x ↦ (u x)⁻¹) Y) c : A) =
      unitaryConj (u (torusBlockCenter L N c.site)) (stepAverageDeriv L N W Y c : A) := by
  have hYY : frameConjInv u (frameConjInv (fun x ↦ (u x)⁻¹) Y) = Y := by
    funext l
    refine Subtype.ext ?_
    rw [coe_frameConjInv_apply, coe_frameConjInv_apply, inv_inv]
    simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
      Unitary.star_mul_self_of_mem (u l.site).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u l.site).2, mul_one]
  rw [coe_stepAverageDeriv_gaugeTransform u W c hW hW' _, hYY, unitaryConj_apply]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
theorem norm_coe_frameConjInv_inv_le {M : ℕ} (u : (ι → ZMod M) → unitary A)
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) {η : ℝ} (hl : ∀ l, ‖(Y l : A)‖ ≤ η)
    (l : LatticeLink (ι → ZMod M) ι) : ‖frameConjInv (fun x ↦ (u x)⁻¹) Y l‖ ≤ η := by
  change ‖((frameConjInv (fun x ↦ (u x)⁻¹) Y l : selfAdjoint A) : A)‖ ≤ η
  rw [coe_frameConjInv_apply, inv_inv, ← unitaryConj_apply, norm_unitaryConj_apply]
  exact hl l

variable (ι) in
/-- The constant `(2 R' + 1)²`, `R' = 2 d R`, of the local frames of one step. -/
def stepFrameConst (L : ℕ) : ℝ :=
  ((2 * frameDepth (ι := ι) (stepFrameRadius ι L) + 1 : ℕ) : ℝ) ^ 2

/-- **The comparison and the coarse link in a local frame**, for a block centre within `L` of the
centre `y` of the frame (`v`): with `ε = 2 (d + 1) L K₀ a₀`, `q(u · W) (Ad(u) Y)` is within
`C₁ (a₀ + ε) η` of the flat average and the averaged link of `u · W` is within `(π/2 + 1) ε` of
`1`. -/
theorem covariant_block_bounds {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {a₀ η : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ₁ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) (hl : ∀ l, ‖(Y l : A)‖ ≤ η)
    (y : ι → ZMod (L * N)) (v : ι → ℤ) (hv : ∀ κ, |v κ| ≤ L) (c : LatticeLink (ι → ZMod N) ι)
    (hcy : torusBlockCenter L N c.site = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + v)) :
    ‖(stepAverageDeriv L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (torusFrame W y (stepFrameRadius ι L)) W)
          (frameConjInv (fun x ↦ (torusFrame W y (stepFrameRadius ι L) x)⁻¹) Y) c : A) -
        linearAverageC L N (fun l ↦ (frameConjInv
          (fun x ↦ (torusFrame W y (stepFrameRadius ι L) x)⁻¹) Y l : A)) c‖ ≤
        stepCompareConst ι A L *
          (a₀ + (2 * (Fintype.card ι + 1) * L : ℕ) * (stepFrameConst ι L * a₀)) * η ∧
      ‖((torusBlockAverageMap L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (torusFrame W y (stepFrameRadius ι L)) W) c :
          unitary A) : A) - 1‖ ≤
        (Real.pi / 2 + 1) * ((2 * (Fintype.card ι + 1) * L : ℕ) * (stepFrameConst ι L * a₀)) := by
  have hRm : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℤ) + L ≤ stepFrameRadius ι L := by
    simp only [stepFrameRadius]
    push_cast
    nlinarith
  have hmar : ∀ κ, frameBoxLow y (stepFrameRadius ι L) κ + (2 * (Fintype.card ι + 1) * L : ℕ) ≤
      ((fun κ ↦ (y κ).valMinAbs) + v) κ ∧ ((fun κ ↦ (y κ).valMinAbs) + v) κ +
        (2 * (Fintype.card ι + 1) * L : ℕ) ≤ frameBoxHigh y (stepFrameRadius ι L) κ := fun κ ↦ by
    have := hv κ
    rw [abs_le] at this
    simp only [frameBoxLow, frameBoxHigh, Pi.add_apply]
    constructor <;> omega
  obtain ⟨hpre, hstr⟩ :=
    torusFrame_blockWord_bounds (L := L) W y _ hN ha₀ (fun p _ ↦ hW p) hmar c.dir
  rw [← hcy] at hpre hstr
  refine ⟨norm_stepAverageDeriv_sub_linearAverageC_le _ ha₀ ha₀ρ₁
    (fun p ↦ (norm_plaquetteHolonomy_gaugeTransform_sub_one
      (e := (Pi.single · 1)) _ W p).trans_le (hW p)) c hpre hstr _
      (norm_coe_frameConjInv_inv_le _ Y hl), ?_⟩
  exact norm_blockAverage_sub_one_le (Pi.single · 1) (NeZero.pos L) _ _ _
    (fun t ht ↦ by
      have h := hpre t ht _ le_rfl
      rw [List.take_length] at h
      exact h)
    (by
      have h := hstr L le_rfl
      rw [show (List.replicate L (c.dir, true)).take L = List.replicate L (c.dir, true) by
        simp] at h
      exact h)

/-- **The link bound in the covariant norm.** -/
theorem covariant_link_bound {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ₁ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hl : ∀ l, ‖(Y l : A)‖ ≤ r * σ)
    (hc : ∀ p, ‖covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖(stepAverageDeriv L N W Y c : A)‖ ≤ (1 + linkStokesConstant ι L * σ / L) * r * (L * σ) +
      (linkStokesConstant ι L * (32 * stepFrameConst ι L) +
        stepCompareConst ι A L * (1 + (2 * (Fintype.card ι + 1) * L : ℕ) * stepFrameConst ι L)) *
          a₀ * (r * σ) := by
  set R := stepFrameRadius ι L with hR
  set y := torusBlockCenter L N c.site with hydef
  set u := torusFrame W y R with hudef
  set K₀ := stepFrameConst ι L with hK₀
  set m : ℕ := 2 * (Fintype.card ι + 1) * L with hm
  set η := r * σ with hηdef
  have hη : 0 ≤ η := mul_nonneg hr hσ.le
  have hCS0 := linkStokesConstant_nonneg (ι := ι) L
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀, stepFrameConst]; positivity
  have hRD : ((2 * Fintype.card ι * L + 2 * L + 2 : ℕ) : ℤ) + 1 ≤ R := by
    simp only [hR, stepFrameRadius]
    push_cast
    nlinarith
  have hcy :
      torusBlockCenter L N c.site = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + 0) := by
    rw [add_zero, ZMod.torusCast_valMinAbs]
  obtain ⟨hq, -⟩ := covariant_block_bounds hN W ha₀ ha₀ρ₁ hW Y hl y 0 (fun κ ↦ by simp) c hcy
  rw [coe_stepAverageDeriv_frame W u c
    (differentiableAt_stepCoord_apply (differentiableAt_stepCoord W ha₀ ha₀ρ₁ hW) c)
    (differentiableAt_stepCoord_apply (differentiableAt_stepCoord _ ha₀ ha₀ρ₁ fun p ↦
      (norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) _ W p).trans_le
        (hW p)) c)] at hq
  have hβ : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L + 2 →
        ‖curlC (Pi.single · 1) (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) p‖ ≤
          r * σ ^ 2 + 32 * (K₀ * a₀) * η := by
    rintro ⟨x, μ, ν, hμν⟩ hx
    set v : ι → ℤ := fun κ ↦ (x κ - y κ).valMinAbs with hvdef
    have hxz : x = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + v) := by
      funext κ
      simp [hvdef, ZMod.coe_valMinAbs]
    have hvD : ∀ κ, |((fun κ ↦ (y κ).valMinAbs) + v) κ - (y κ).valMinAbs| ≤
        ((2 * Fintype.card ι * L + 2 * L + 2 : ℕ) : ℤ) := fun κ ↦ by
      simp only [Pi.add_apply, add_sub_cancel_left, hvdef]
      have h1 : (((x κ - y κ).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist x y := by
        unfold torusDist
        exact Finset.single_le_sum (f := fun ν ↦ (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ κ)
      have h2 : (((x κ - y κ).valMinAbs.natAbs : ℕ) : ℝ) ≤
          ((2 * Fintype.card ι * L + 2 * L + 2 : ℕ) : ℝ) := by
        push_cast
        exact h1.trans hx
      have h3 : (x κ - y κ).valMinAbs.natAbs ≤ 2 * Fintype.card ι * L + 2 * L + 2 := by
        exact_mod_cast h2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h3
    have h := norm_curlC_frameConjInv_le W y R hN ha₀ hW Y hl _ _ hRD hvD hμν
    rw [← hxz] at h
    have := hc ⟨x, μ, ν, hμν⟩
    change _ ≤ _ + 32 * (K₀ * a₀) * η at h
    linarith
  have hS := norm_linearAverageC_le_of_curl
    (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) c
    (fun l ↦ norm_coe_frameConjInv_inv_le u Y hl l)
    (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hK₀0 ha₀)) hη))
    hβ
  have e₁ : ‖(stepAverageDeriv L N W Y c : A)‖ =
      ‖unitaryConj (u (torusBlockCenter L N c.site)) (stepAverageDeriv L N W Y c : A)‖ :=
    (norm_unitaryConj_apply _ _).symm
  have e₂ : (1 + linkStokesConstant ι L * σ / L) * r * (L * σ) =
      L * η + linkStokesConstant ι L * (r * σ ^ 2) := by
    rw [hηdef]
    have : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos L).ne'
    field_simp
  rw [e₁, e₂]
  have h3 := norm_le_insert' (unitaryConj (u (torusBlockCenter L N c.site))
    (stepAverageDeriv L N W Y c : A))
    (linearAverageC L N (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) c)
  have h4 : (linkStokesConstant ι L * (32 * K₀) + stepCompareConst ι A L * (1 + m * K₀)) * a₀ * η =
      linkStokesConstant ι L * (32 * (K₀ * a₀) * η) +
        stepCompareConst ι A L * (a₀ + m * (K₀ * a₀)) * η := by ring
  rw [h4]
  nlinarith




/-- **The coarse covariant curl bound**: given the link bound `Λ` at every coarse link, the
covariant curl of `q(W) Y` at the averaged background is at most
`L² (r σ² + 32 K₀ a₀ η) + 4 C₁ (a₀ + ε) η + 32 (π/2 + 1) ε Λ`, `ε = 2 (d + 1) L K₀ a₀`,
`C₁ = stepCompareConst`. -/
theorem covariant_curl_bound {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ₁ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) {σ r Λ : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hl : ∀ l, ‖(Y l : A)‖ ≤ r * σ)
    (hc : ∀ p, ‖covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2)
    (hlink : ∀ c, ‖(stepAverageDeriv L N W Y c : A)‖ ≤ Λ) (P : LatticePlaquette (ι → ZMod N) ι) :
    ‖covariantCurlC (Pi.single · 1) (torusBlockAverageMap L N W)
        (fun c ↦ (stepAverageDeriv L N W Y c : A)) P‖ ≤
      L ^ 2 * (r * σ ^ 2 + 32 * (stepFrameConst ι L * a₀) * (r * σ)) +
        4 * (stepCompareConst ι A L *
          (a₀ + (2 * (Fintype.card ι + 1) * L : ℕ) * (stepFrameConst ι L * a₀)) * (r * σ)) +
        32 * ((Real.pi / 2 + 1) * ((2 * (Fintype.card ι + 1) * L : ℕ) *
          (stepFrameConst ι L * a₀))) * Λ := by
  obtain ⟨z₀, μ, ν, hμν⟩ := P
  set R := stepFrameRadius ι L with hR
  set y := torusBlockCenter L N z₀ with hydef
  set u := torusFrame W y R with hudef
  set W' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W with hW'def
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'def
  set Z : LatticeLink (ι → ZMod N) ι → A := fun c ↦ (stepAverageDeriv L N W' Y' c : A)
    with hZdef
  set K₀ := stepFrameConst ι L with hK₀
  set m : ℕ := 2 * (Fintype.card ι + 1) * L with hm
  set η := r * σ with hηdef
  have hη : 0 ≤ η := mul_nonneg hr hσ.le
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀, stepFrameConst]; positivity
  have hR3 : ((3 * L : ℕ) : ℤ) + 1 ≤ R := by
    simp only [hR, stepFrameRadius]
    push_cast
    nlinarith
  have hdW := differentiableAt_stepCoord W ha₀ ha₀ρ₁ hW
  have hdW' := differentiableAt_stepCoord W' ha₀ ha₀ρ₁ fun p ↦
    (norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) _ W p).trans_le (hW p)
  -- the covariant curl at the coarse level, in the coarse frame
  have hZ : frameConjC (fun z ↦ u (torusBlockCenter L N z))
      (fun c ↦ (stepAverageDeriv L N W Y c : A)) = Z :=
    funext fun c ↦ by
      rw [frameConjC_apply]
      exact (coe_stepAverageDeriv_frame W u c (differentiableAt_stepCoord_apply hdW c)
        (differentiableAt_stepCoord_apply hdW' c) Y).symm
  have hV : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun z ↦ u (torusBlockCenter L N z)) (torusBlockAverageMap L N W) =
      torusBlockAverageMap L N W' := (torusBlockAverageMap_gaugeTransform u W).symm
  have hcurl := covariantCurlC_gaugeTransform (Pi.single · (1 : ZMod N))
    (torusBlockAverageMap L N W) (fun z ↦ u (torusBlockCenter L N z))
    (fun c ↦ (stepAverageDeriv L N W Y c : A)) ⟨z₀, μ, ν, hμν⟩
  rw [hZ, hV] at hcurl
  rw [← norm_unitaryConj_apply (u (torusBlockCenter L N z₀)), ← hcurl]
  have hZn : ∀ c, ‖Z c‖ ≤ Λ := fun c ↦ by
    calc ‖Z c‖ = ‖unitaryConj (u (torusBlockCenter L N c.site))
          (stepAverageDeriv L N W Y c : A)‖ :=
          congrArg norm (coe_stepAverageDeriv_frame W u c (differentiableAt_stepCoord_apply hdW c)
            (differentiableAt_stepCoord_apply hdW' c) Y)
      _ = ‖(stepAverageDeriv L N W Y c : A)‖ := norm_unitaryConj_apply _ _
      _ ≤ Λ := hlink c
  -- the four coarse links
  have hc₀ : torusBlockCenter L N z₀ = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + 0) := by
    rw [add_zero, ZMod.torusCast_valMinAbs]
  have hsingle (κ : ι) : ∀ κ', |(L • (Pi.single κ (1 : ℤ) : ι → ℤ)) κ'| ≤ L := fun κ' ↦ by
    by_cases h' : κ' = κ <;> simp [h']
  have hcκ (κ : ι) : torusBlockCenter L N (z₀ + Pi.single κ 1) =
      ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + L • (Pi.single κ (1 : ℤ))) := by
    rw [torusBlockCenter_add_single, map_add, ZMod.torusCast_valMinAbs, map_nsmul,
      ZMod.torusCast_single]
  obtain ⟨hq₁, hb₁⟩ := covariant_block_bounds hN W ha₀ ha₀ρ₁ hW Y hl y 0
    (fun κ ↦ by simp) ⟨z₀, μ⟩ hc₀
  obtain ⟨hq₂, hb₂⟩ := covariant_block_bounds hN W ha₀ ha₀ρ₁ hW Y hl y _
    (hsingle μ) ⟨z₀ + Pi.single μ 1, ν⟩ (hcκ μ)
  obtain ⟨hq₃, hb₃⟩ := covariant_block_bounds hN W ha₀ ha₀ρ₁ hW Y hl y _
    (hsingle ν) ⟨z₀ + Pi.single ν 1, μ⟩ (hcκ ν)
  obtain ⟨hq₄, hb₄⟩ := covariant_block_bounds hN W ha₀ ha₀ρ₁ hW Y hl y 0
    (fun κ ↦ by simp) ⟨z₀, ν⟩ hc₀
  have hcmp := norm_covariantCurlC_sub_curlC_le_of_links (Pi.single · (1 : ZMod N))
    (torusBlockAverageMap L N W') Z hZn ⟨z₀, μ, ν, hμν⟩ hb₁ hb₂ hb₃ hb₄
  -- the flat curl of the averaged field
  have hβ' : ∀ n ∈ blockOffsets L, ∀ s ∈ Finset.range L, ∀ t ∈ Finset.range L,
      ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A))
        ⟨torusBlockCenter L N z₀ + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, hμν⟩‖ ≤ r * σ ^ 2 + 32 * (K₀ * a₀) * η := by
    intro n hn s hs t ht
    rw [Finset.mem_range] at hs ht
    have hx := torusCast_blockSquare (M := L * N) y n s t μ ν
    have hzD : ∀ κ, |((fun κ ↦ (y κ).valMinAbs) + (∑ κ', n κ' • (Pi.single κ' (1 : ℤ) : ι → ℤ) +
        s • (Pi.single μ (1 : ℤ) : ι → ℤ) + t • (Pi.single ν (1 : ℤ) : ι → ℤ))) κ -
          (y κ).valMinAbs| ≤ ((3 * L : ℕ) : ℤ) := fun κ ↦ by
      rw [Pi.add_apply, add_sub_cancel_left]
      exact abs_blockSquare_le hn hs ht μ ν κ
    have h := norm_curlC_frameConjInv_le W y R hN ha₀ hW Y hl _ (3 * L) hR3 hzD hμν
    rw [hx] at h
    have := hc ⟨y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩
    change _ ≤ _ + 32 * (K₀ * a₀) * η at h
    linarith
  have hQ := norm_curlC_linearAverageC_le_of_forall (fun l ↦ (Y' l : A)) z₀ hμν hβ'
  -- assemble
  set D : LatticeLink (ι → ZMod N) ι → A := fun c ↦
    Z c - linearAverageC L N (fun l ↦ (Y' l : A)) c with hD
  have hsplit : curlC (Pi.single · 1) Z ⟨z₀, μ, ν, hμν⟩ =
      curlC (Pi.single · 1) (linearAverageC L N (fun l ↦ (Y' l : A))) ⟨z₀, μ, ν, hμν⟩ +
        (D ⟨z₀, μ⟩ + D ⟨z₀ + Pi.single μ 1, ν⟩ - D ⟨z₀ + Pi.single ν 1, μ⟩ - D ⟨z₀, ν⟩) := by
    simp only [curlC_eq_sub, hD]
    abel
  have hDsum : ‖D ⟨z₀, μ⟩ + D ⟨z₀ + Pi.single μ 1, ν⟩ - D ⟨z₀ + Pi.single ν 1, μ⟩ -
      D ⟨z₀, ν⟩‖ ≤ 4 * (stepCompareConst ι A L * (a₀ + m * (K₀ * a₀)) * η) := by
    have t₁ := norm_sub_le (D ⟨z₀, μ⟩ + D ⟨z₀ + Pi.single μ 1, ν⟩ - D ⟨z₀ + Pi.single ν 1, μ⟩)
      (D ⟨z₀, ν⟩)
    have t₂ := norm_sub_le (D ⟨z₀, μ⟩ + D ⟨z₀ + Pi.single μ 1, ν⟩) (D ⟨z₀ + Pi.single ν 1, μ⟩)
    have t₃ := norm_add_le (D ⟨z₀, μ⟩) (D ⟨z₀ + Pi.single μ 1, ν⟩)
    linarith
  have hflat : ‖curlC (Pi.single · 1) Z ⟨z₀, μ, ν, hμν⟩‖ ≤
      L ^ 2 * (r * σ ^ 2 + 32 * (K₀ * a₀) * η) +
        4 * (stepCompareConst ι A L * (a₀ + m * (K₀ * a₀)) * η) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hQ hDsum)
  have hcov' := norm_le_insert' (covariantCurlC (Pi.single · (1 : ZMod N))
    (torusBlockAverageMap L N W') Z ⟨z₀, μ, ν, hμν⟩) (curlC (Pi.single · 1) Z ⟨z₀, μ, ν, hμν⟩)
  linarith


/-- **The one-step bounds in the covariant norm** (M1): there are `C ≥ 0` and `0 < ρ ≤ 1`,
depending on `d`, `L` and `A` only, such that on every torus `(ℤ/LN)^ι` with
`2 (2 (d + 2) L + 4) < L N`, at every background `W` whose plaquettes are within `a₀ < ρ` of `1`,
for every field `Y` with `‖Y(l)‖ ≤ r σ` and `‖h^W_{∂p}(Y)‖ ≤ r σ²` (`0 < σ ≤ 1`):
`‖q(W) Y (c)‖ ≤ (1 + C_S σ / L) r (L σ) + C a₀ r σ` and, at the averaged background `M(W)`,
`‖h^{M(W)}_{∂P}(q(W) Y)‖ ≤ r (L σ)² + C a₀ r σ`. Every coarse link and plaquette is read in its
local frame (`torusFrame`), where the background is within `O(a₀)` of `1`
(`covariant_link_bound`, `covariant_curl_bound`). -/
theorem exists_covariant_step_bounds (L : ℕ) [NeZero L] :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (N : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) →
      ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) {σ r : ℝ}, 0 < σ → σ ≤ 1 →
        0 ≤ r → (∀ l, ‖(Y l : A)‖ ≤ r * σ) →
        (∀ p, ‖covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2) →
        (∀ c, ‖(stepAverageDeriv L N W Y c : A)‖ ≤
          (1 + linkStokesConstant ι L * σ / L) * r * (L * σ) + C * a₀ * (r * σ)) ∧
        ∀ P, ‖covariantCurlC (Pi.single · 1) (torusBlockAverageMap L N W)
          (fun c ↦ (stepAverageDeriv L N W Y c : A)) P‖ ≤ r * (L * σ) ^ 2 + C * a₀ * (r * σ) := by
  set C₁ := stepCompareConst ι A L with hC₁def
  have hC₁ : 0 ≤ C₁ := stepCompareConst_nonneg L
  set K₀ := stepFrameConst ι L with hK₀
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀, stepFrameConst]; positivity
  set m : ℕ := 2 * (Fintype.card ι + 1) * L with hm
  set CS := linkStokesConstant ι L with hCS
  have hCS0 : 0 ≤ CS := linkStokesConstant_nonneg (ι := ι) L
  set CA : ℝ := CS * (32 * K₀) + C₁ * (1 + m * K₀) with hCA
  have hCA0 : 0 ≤ CA := by positivity
  set CB : ℝ := L ^ 2 * (32 * K₀) + 4 * (C₁ * (1 + m * K₀)) +
    32 * ((Real.pi / 2 + 1) * (m * K₀)) * (L + CS + CA) with hCB
  have hCB0 : 0 ≤ CB := by positivity
  refine ⟨CA + CB, min (stepCompareRadius ι A L) 1, by positivity,
    lt_min (stepCompareRadius_pos L) one_pos, min_le_right _ _,
    fun N _ hN W a₀ ha₀ ha₀ρ hW Y σ r hσ hσ1 hr hl hc ↦ ?_⟩
  have ha₀1 : a₀ ≤ 1 := (ha₀ρ.trans_le (min_le_right _ _)).le
  have ha₀ρ₁ : a₀ < stepCompareRadius ι A L := ha₀ρ.trans_le (min_le_left _ _)
  set η := r * σ with hηdef
  have hη : 0 ≤ η := mul_nonneg hr hσ.le
  set Λ := (1 + CS * σ / L) * r * (L * σ) + CA * a₀ * η with hΛ
  have hlink : ∀ c, ‖(stepAverageDeriv L N W Y c : A)‖ ≤ Λ := fun c ↦
    covariant_link_bound hN W ha₀ ha₀ρ₁ hW Y hσ hr hl hc c
  have hCBη : 0 ≤ CB * a₀ * η := mul_nonneg (mul_nonneg hCB0 ha₀) hη
  refine ⟨fun c ↦ (hlink c).trans (by
      linarith [show (CA + CB) * a₀ * η = CA * a₀ * η + CB * a₀ * η by ring]),
    fun P ↦ (covariant_curl_bound hN W ha₀ ha₀ρ₁ hW Y hσ hr hl hc hlink P).trans ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  -- the arithmetic of the coarse curl bound
  have hrσ : r * σ ^ 2 ≤ η := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_right hη hσ1
  have hΛ' : Λ ≤ η * (L + CS + CA) := by
    have e : (1 + CS * σ / L) * r * (L * σ) = L * η + CS * (r * σ ^ 2) := by
      rw [hηdef]
      field_simp
    have h1 : CS * (r * σ ^ 2) ≤ CS * η := mul_le_mul_of_nonneg_left hrσ hCS0
    have h2 : CA * a₀ * η ≤ CA * η := by
      have := mul_le_mul_of_nonneg_right ha₀1 (mul_nonneg hCA0 hη)
      linarith [show CA * a₀ * η = a₀ * (CA * η) by ring]
    rw [hΛ, e]
    linarith [show η * (L + CS + CA) = L * η + CS * η + CA * η by ring]
  have hεb : 0 ≤ 32 * ((Real.pi / 2 + 1) * (m * (K₀ * a₀))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hΛ' hεb
  have e : r * (L * σ) ^ 2 + (CA + CB) * a₀ * η =
      L ^ 2 * (r * σ ^ 2) + CA * a₀ * η + L ^ 2 * (32 * (K₀ * a₀) * η) +
        4 * (C₁ * (a₀ + m * (K₀ * a₀)) * η) +
        32 * ((Real.pi / 2 + 1) * (m * (K₀ * a₀))) * (η * (L + CS + CA)) := by
    rw [hCB, hηdef]
    ring
  have hCAη : 0 ≤ CA * a₀ * η := by positivity
  rw [e]
  linarith [show L ^ 2 * (r * σ ^ 2 + 32 * (K₀ * a₀) * η) =
    L ^ 2 * (r * σ ^ 2) + L ^ 2 * (32 * (K₀ * a₀) * η) by ring]

end Step

end LatticeGauge
