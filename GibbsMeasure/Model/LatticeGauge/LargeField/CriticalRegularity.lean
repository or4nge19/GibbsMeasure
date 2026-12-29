/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# The regularity of critical configurations: the halving reset of CMP 102b Proposition 8

T. Bałaban, *The variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`),
§F. Proposition 8 (F.md:173): "if `U` is a critical configuration of (5) in the space (6) with `V`
satisfying (7), and if `ε₀ ≤ a₅`, then `U` belongs to the space (8)", i.e. to
`𝔘_k({Ω_j}, B₃ ε₁)`. Its proof (F.md:3–171) has two parts:

* **the one step** (F.md:3–169, ending at F.md:171): by the axial and Landau gauges on the cubes,
  the linear estimates (L1)–(L7) and Eq. (158), "`U_k` belongs to the space (2) with
  `max {B₃ ε₁, ½ ε₀}` instead of `ε₀`";
* **the halving reset** (F.md:171): "If `½ ε₀ ≤ B₃ ε₁`, then the required regularity is proved. If
  `½ ε₀ > B₃ ε₁`, then we apply again the whole reasoning with `½ ε₀` instead of `ε₀`. We continue
  this way until we reach the bound `B₃ ε₁`."

This file proves the halving reset, so that Proposition 8 is reduced to its one step, and the end
of the one step (F.md:167–171, from the local representatives (167) to the space (2)):

* `mem_domainRegularSet_of_flatRepresentatives`: **the end of the one step** (F.md:167: "(168)
  … similarly for `|∂U₁ - 1|`. Again using the fact that `U₁` is a gauge transformed `U′_k` on
  `Δ₀`, and that the conditions (2) are gauge invariant, we conclude …"): if at every link and
  every plaquette meeting the region a gauge transform of `U` is a flat twist `e^{i Y}` on the
  plaquettes through it, with `|Y| ≤ a ℓ⁻¹`, `|∇Y| ≤ a ℓ⁻²`, `|∂⋆∂Y| ≤ a ℓ⁻³` at its layer scale
  `ℓ = L^j` (CMP 102b (167) at `Δ₀`), then `U ∈ 𝔘_k({Ω_j}, β)` for `a + 86 d a² < β`,
  `2 a + 8 a² < β`, `a ≤ 1` (the basic estimate (168), `norm_plaquetteDivergence_twistField_one_le`,
  and the plaquette expansion; the plaquette condition `2 a + 8 a² < β` is the one of rs28 L7: the
  printed (167) with `1/8` gives `a = β/2`, too large for it; `K a₅ ≤ 1/16` gives `a ≤ 3β/8`);
  witness `one_mem_domainRegularSet_of_flatRepresentatives`;

* `le_quarter_mul_max_of_kernel_sum`: **reduction of (164) to (161), (160), (155), (162), (163)**
  (rs29 §3): a read-out bounded by the kernel sum of (161), with the inner sources at
  `K₀ M_Δ (D + 1) ε₁` and the others at `K₀ M_Δ (D + 1) ε₀` beyond the collar `ρ`, the count
  `S` of (162), `B₃ = 4 K₀ S` and `B₃ e^{-δ₀ ρ/2} ≤ 1/2`, is at most `¼ M_Δ max {B₃ ε₁, ½ ε₀}`;
  the read-outs of the carrier's flat `H` are such read-outs (L4:
  `exists_le_quarter_mul_max_towerFlatVariationalH`, on a stencil
  `exists_stencil_le_quarter_towerFlatVariationalH`, the data bounds as premises);

* `IsCriticalConfiguration.mono`: a critical configuration of a class is critical in every
  smaller class containing it (fewer admissible curves);
* `IsCriticalConfiguration.mem_of_halving`: for a monotone family of classes `R ε`, if every
  critical configuration of `R ε₀` with `ε₀ ≤ a` lies in `R (max b (ε₀ / 2))`, `b > 0`, then
  every critical configuration of `R ε₀` with `ε₀ ≤ a` lies in `R b`;
* `LargeField.exists_isMinimalConfiguration_of_step_of_separated_of_halving`: the existence
  clause of Theorem 1 reduced to Proposition 7 (second clause) and the one step of Proposition 8
  (`h₈` of `exists_isMinimalConfiguration_of_step_of_separated` discharged by the halving reset);
* `LargeField.mem_domainRegularSet_of_isCriticalConfiguration_of_halving`: **reduction of [CMP 102b,
  Proposition 8] to its one step** at the carrier objects (the action (5) on `Ω₀`,
  `domainWilsonAction`; the space (6) at `ε₀`, `domainRegularSet` with Bałaban's `D⋆ ∂U`,
  `plaquetteDivergence`; the fibre of the data, `mixedData`; critical configurations in the matrix
  coordinates of the links). For `Ω₀` a large torus the one step is proved:
  `LargeField.exists_mem_domainRegularSet_max_of_isCriticalConfiguration`
  (`…LargeField.CriticalRegularityChart`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **A critical configuration is critical in every smaller class containing it**: a curve which
stays in the smaller class and the fibre near `0` stays in the larger one. -/
theorem IsCriticalConfiguration.mono {C D E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {j : C → E} {S : C → ℝ} {M : C → D} {R R' : Set C} {V : D} {U : C}
    (h : IsCriticalConfiguration j S M R V U) (hR : R' ⊆ R) (hU : U ∈ R') :
    IsCriticalConfiguration j S M R' V U :=
  ⟨hU, h.2.1, fun γ hγ hev hd ↦ h.2.2 γ hγ (hev.mono fun _ ht ↦ ⟨hR ht.1, ht.2⟩) hd⟩

/-- **The halving reset of CMP 102b Proposition 8** (F.md:171, "we apply again the whole reasoning
with `½ ε₀` instead of `ε₀`. We continue this way until we reach the bound `B₃ ε₁`"): let `R ε`
be a monotone family of classes and `b > 0`. If every critical configuration of `R ε₀`,
`ε₀ ≤ a`, lies in `R (max b (ε₀ / 2))` (the one step), then every critical configuration of
`R ε₀`, `ε₀ ≤ a`, lies in `R b`. After `n` steps it lies in `R (max b (ε₀ / 2ⁿ))` and is critical
there (`IsCriticalConfiguration.mono`); `ε₀ / 2ⁿ ≤ b` for `n` large. -/
theorem IsCriticalConfiguration.mem_of_halving {C D E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {j : C → E} {S : C → ℝ} {M : C → D} {R : ℝ → Set C} (hR : Monotone R)
    {V : D} {a b : ℝ} (hb : 0 < b)
    (hstep : ∀ ε₀ ≤ a, ∀ U, IsCriticalConfiguration j S M (R ε₀) V U →
      U ∈ R (max b (ε₀ / 2)))
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ a) {U : C} (hU : IsCriticalConfiguration j S M (R ε₀) V U) :
    U ∈ R b := by
  rcases le_or_gt ε₀ b with h | h
  · exact hR h hU.1
  have key : ∀ m : ℕ, IsCriticalConfiguration j S M (R (max b (ε₀ / 2 ^ m))) V U := by
    intro m
    induction m with
    | zero => simpa [max_eq_right h.le] using hU
    | succ m ih =>
      have hle : max b (ε₀ / 2 ^ m) ≤ a :=
        max_le (h.le.trans hε₀) ((div_le_self (by linarith) (one_le_pow₀ one_le_two)).trans hε₀)
      have hmem := hstep _ hle U ih
      have heq : max b (max b (ε₀ / 2 ^ m) / 2) = max b (ε₀ / 2 ^ (m + 1)) := by
        rw [← max_div_div_right zero_le_two, ← max_assoc, max_eq_left (half_le_self hb.le),
          pow_succ, ← div_div]
      rw [heq] at hmem
      refine ih.mono (hR (max_le_max le_rfl ?_)) hmem
      rw [pow_succ, ← div_div]
      exact half_le_self (div_nonneg (by linarith) (by positivity))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ε₀ / b) one_lt_two
  have hm' : ε₀ / 2 ^ m ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hb] at hm
    linarith [mul_comm b ((2 : ℝ) ^ m)]
  simpa [max_eq_left hm'] using (key m).1

/-! ### The end of the one step: local flat representatives give the class -/

section Representatives

variable {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] (e : ι → X)

/-- **The end of the one step of CMP 102b Proposition 8** (F.md:167–171): let `a ≤ 1`,
`a + 86 d a² < β` and `2 a + 8 a² < β`, `d = |ι|`. If for every link `l` meeting `Y` a gauge
transform of `U` equals a flat twist `e^{i Y_l}` (`twistField 1`) on the plaquettes through `l`,
with `‖Y_l‖ ≤ a s`, `‖∇Y_l‖ ≤ a s²` on a set `Ξ` containing the complete stencil of `l` and
`‖∂⋆∂Y_l(l)‖ ≤ a s³` (`curlAdjointCurl` at the flat background), `s = L^{-j}` at the layer `j`
of `l` (CMP 102b (167) at the cube `Δ₀` of `l`, in the units of the unit lattice), and if for every
plaquette `p` meeting `Y` a gauge transform of `U` equals a flat twist `e^{i Y_p}` on the links of
`p` with `‖Y_p‖ ≤ a s` there and its two covariant differences `≤ a s²`, `s` at the layer of `p`,
then `U ∈ 𝔘_k({Ω_j}, β)` (`domainRegularSet` with Bałaban's `D⋆ ∂U`). The links by the basic
estimate (168) (`norm_plaquetteDivergence_twistField_one_le`): `‖D⋆ ∂U(l)‖ ≤ s³ (a + 86 d a²)`;
the plaquettes by the plaquette expansion (`exists_squareHolonomy_twistField_expansion`):
`‖U(∂p) - 1‖ ≤ s² (2 a + 8 a²)`; both are gauge invariant. -/
theorem mem_domainRegularSet_of_flatRepresentatives {L k : ℕ} (hL : 0 < L)
    {Ω : ℕ → Finset X} {Y : Set X} {U : LatticeLink X ι → unitary A} {a β : ℝ} (ha : a ≤ 1)
    (hlink : a + 86 * Fintype.card ι * a ^ 2 < β) (hplaq : 2 * a + 8 * a ^ 2 < β)
    (hl : ∀ l : LatticeLink X ι, l.Meets e Y →
      ∃ (u : X → unitary A) (Yl : LatticeLink X ι → selfAdjoint A) (Ξ : Set X),
        (∀ p : LatticePlaquette X ι, l ∈ p.links e → ∀ l' ∈ p.links e,
          gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
            twistField 1 Yl l') ∧
        (∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
          l.site + e l.dir - e ν ∈ Ξ) ∧
        (∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
          ‖(Yl l' : A)‖ ≤ a * levelSpacing L (linkLayer e k Ω l)) ∧
        (∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
          ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yl l : A)) ν l'‖ ≤
            a * levelSpacing L (linkLayer e k Ω l) ^ 2) ∧
        ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1 (fun l ↦ (Yl l : A)) l‖ ≤
          a * levelSpacing L (linkLayer e k Ω l) ^ 3)
    (hp : ∀ p : LatticePlaquette X ι, p.Meets e Y →
      ∃ (u : X → unitary A) (Yp : LatticeLink X ι → selfAdjoint A),
        (∀ l' ∈ p.links e, gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
          twistField 1 Yp l') ∧
        (∀ l' ∈ p.links e, ‖(Yp l' : A)‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p)) ∧
        ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A)) p.dir1
          ⟨p.site, p.dir2⟩‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p) ^ 2 ∧
        ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A)) p.dir2
          ⟨p.site, p.dir1⟩‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p) ^ 2) :
    U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ β) (fun _ ↦ β) Ω k Y := by
  refine ⟨fun p hpY ↦ ?_, fun l hlY ↦ ?_⟩
  · -- the plaquettes
    obtain ⟨u, Yp, heq, hY, hh, hk⟩ := hp p hpY
    set s := levelSpacing L (plaquetteLayer e k Ω p)
    have hs : 0 < s := levelSpacing_pos hL _
    rw [← norm_plaquetteHolonomy_gaugeTransform_sub_one u U p,
      plaquetteHolonomy_congr_of_links heq]
    have hm (l' : LatticeLink X ι) (h : l' ∈ p.links e) : ‖(Yp l' : A)‖ ≤ a * s := hY l' h
    obtain ⟨E, V, hΔ, hR₂, -, -, -, hT⟩ := exists_squareHolonomy_twistField_expansion e 1 Yp
      one_ne_zero p.site p.dir1 p.dir2 (r := a * s) (γ := a * s ^ 2) (ε := 0)
      (hm _ (LatticePlaquette.mem_links.2 (Or.inl rfl)))
      (hm _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl rfl))))
      (hm _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl)))))
      (hm _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))))
      (by rw [abs_one, one_mul]; exact hh) (by rw [abs_one, one_mul]; exact hk)
      (by simp [squareHolonomy])
    have h1 : ((squareHolonomy e (1 : LatticeLink X ι → unitary A) p.site p.dir1 p.dir2 :
        unitary A) : A) = 1 := by simp [squareHolonomy]
    rw [h1, mul_zero] at hΔ
    change ‖((squareHolonomy e (twistField 1 Yp) p.site p.dir1 p.dir2 : unitary A) : A) - 1‖ <
      β * s ^ 2
    have e₁ : ((squareHolonomy e (twistField 1 Yp) p.site p.dir1 p.dir2 : unitary A) : A) - 1 =
        (((squareHolonomy e (twistField 1 Yp) p.site p.dir1 p.dir2 : unitary A) : A) - 1 -
          (E - 1)) + (E - 1 - I • covariantSquareCurl e (1 : LatticeLink X ι → unitary A)
            (fun l ↦ (Yp l : A)) p.site p.dir1 p.dir2) +
          I • covariantSquareCurl e (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A))
            p.site p.dir1 p.dir2 := by abel
    rw [e₁]
    have n₁ := norm_add₃_le (a := ((squareHolonomy e (twistField 1 Yp) p.site p.dir1 p.dir2 :
        unitary A) : A) - 1 - (E - 1))
      (b := E - 1 - I • covariantSquareCurl e (1 : LatticeLink X ι → unitary A)
        (fun l ↦ (Yp l : A)) p.site p.dir1 p.dir2)
      (c := I • covariantSquareCurl e (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A))
        p.site p.dir1 p.dir2)
    rw [norm_smul, Complex.norm_I, one_mul] at n₁
    have hs2 : s ^ 2 * (2 * a + 8 * a ^ 2) < s ^ 2 * β :=
      mul_lt_mul_of_pos_left hplaq (by positivity)
    nlinarith
  · -- the links
    obtain ⟨u, Yl, Ξ, heq, hΞ, hY, hg, hc⟩ := hl l hlY
    set s := levelSpacing L (linkLayer e k Ω l)
    have hs : 0 < s := levelSpacing_pos hL _
    have hgauge : ‖plaquetteDivergence e 1 U l‖ =
        ‖plaquetteDivergence e 1 (twistField 1 Yl) l‖ := by
      rw [← plaquetteDivergence_congr_of_links e 1 heq, plaquetteDivergence_gaugeTransform,
        ← unitaryConj_apply, norm_unitaryConj_apply]
    change ‖plaquetteDivergence e 1 U l‖ < β * s ^ 3
    rw [hgauge]
    have hℓ : (0 : ℝ) < s⁻¹ := inv_pos.2 hs
    have key := norm_plaquetteDivergence_twistField_one_le e Yl one_pos l hΞ hℓ ha
      (fun l' h ↦ (hY l' h).trans_eq (by rw [one_mul, div_eq_mul_inv, inv_inv]))
      (fun ν l' h ↦ by
        rw [abs_one, one_mul, one_pow, one_mul, div_eq_mul_inv, inv_pow, inv_inv]
        exact hg ν l' h)
      ((hc.trans_eq (by rw [div_eq_mul_inv, inv_pow, inv_inv])))
    refine key.trans_lt ?_
    rw [one_pow, one_div, inv_pow, inv_inv, mul_comm (s ^ 3)]
    exact mul_lt_mul_of_pos_right hlink (by positivity)

/-- **Witness of `mem_domainRegularSet_of_flatRepresentatives`**: the flat field is its own flat
representative (`u = 1`, `Y = 0`, `a = 0`) at every threshold `β > 0`. -/
theorem one_mem_domainRegularSet_of_flatRepresentatives {L k : ℕ} (hL : 0 < L)
    {Ω : ℕ → Finset X} {Y : Set X} {β : ℝ} (hβ : 0 < β) :
    (1 : LatticeLink X ι → unitary A) ∈
      domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ β) (fun _ ↦ β) Ω k Y := by
  have hY0 : (fun l : LatticeLink X ι ↦ ((0 : LatticeLink X ι → selfAdjoint A) l : A)) = 0 := by
    funext l
    simp
  refine mem_domainRegularSet_of_flatRepresentatives e hL (a := 0) zero_le_one (by simpa)
    (by simpa) (fun l _ ↦ ⟨1, 0, Set.univ, fun _ _ l' _ ↦ by simp [gaugeTransform_apply],
      fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp [covariantGrad_apply], ?_⟩)
    (fun p _ ↦ ⟨1, 0, fun l' _ ↦ by simp [gaugeTransform_apply], fun _ _ ↦ by simp,
      by simp [covariantGrad_apply], by simp [covariantGrad_apply]⟩)
  rw [hY0, curlAdjointCurl_eq]
  simp [covariantSquareCurl_apply]

/-- **The arithmetic of CMP 102b (166)–(168)** (F.md:157–167) with the choice `C_q a₅ ≤ 1/16`
of rs29 §7.3 (the printed (166) has `1/8`: the amplitude is then `t/2`, and `2 a + 8 a² ≥ t` at
`a = t/2` leaves no margin for the plaquettes): for `0 < t`, `0 ≤ ε₀ ≤ 2 t`, `0 ≤ C_q`,
`16 C_q ε₀ ≤ 1`, `20 d t ≤ 1` and `5 t ≤ 1`, the amplitude `a = t/4 + C_q ε₀²` of (165) is at
most `3 t/8` and satisfies `a ≤ 1`, `a + 86 d a² < t`, `2 a + 8 a² < t`, the hypotheses of
`mem_domainRegularSet_of_flatRepresentatives` at the threshold `β = t`. -/
theorem quarterAmplitude_bounds {d t ε₀ Cq : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (hε₀ : 0 ≤ ε₀)
    (hε₀t : ε₀ ≤ 2 * t) (hCq : 0 ≤ Cq) (hq : 16 * (Cq * ε₀) ≤ 1) (htd : 20 * d * t ≤ 1)
    (ht5 : 5 * t ≤ 1) :
    t / 4 + Cq * ε₀ ^ 2 ≤ 1 ∧ t / 4 + Cq * ε₀ ^ 2 + 86 * d * (t / 4 + Cq * ε₀ ^ 2) ^ 2 < t ∧
      2 * (t / 4 + Cq * ε₀ ^ 2) + 8 * (t / 4 + Cq * ε₀ ^ 2) ^ 2 < t := by
  have h1 : Cq * ε₀ ^ 2 ≤ t / 8 := by
    have e₁ : Cq * ε₀ ^ 2 = (Cq * ε₀) * ε₀ := by ring
    have e₂ : (Cq * ε₀) * ε₀ ≤ 1 / 16 * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀
    linarith
  have ha0 : 0 ≤ t / 4 + Cq * ε₀ ^ 2 := by positivity
  have ha : t / 4 + Cq * ε₀ ^ 2 ≤ 3 * t / 8 := by linarith
  have ha2 : (t / 4 + Cq * ε₀ ^ 2) ^ 2 ≤ (3 * t / 8) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  refine ⟨by linarith, ?_, ?_⟩
  · have k₁ : 86 * d * (t / 4 + Cq * ε₀ ^ 2) ^ 2 ≤ 86 * d * (3 * t / 8) ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    have k₂ : 86 * d * (3 * t / 8) ^ 2 = 774 / 64 * (d * t) * t := by ring
    have k₃ : 774 / 64 * (d * t) * t ≤ 774 / 64 * (1 / 20) * t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) ≤ 774 / 64)) ht.le
    linarith
  · have k₁ : 8 * (t / 4 + Cq * ε₀ ^ 2) ^ 2 ≤ 8 * (3 * t / 8) ^ 2 := by linarith
    have k₂ : 8 * (3 * t / 8) ^ 2 = 9 / 8 * t * t := by ring
    have k₃ : 9 / 8 * t * t ≤ 9 / 8 * (1 / 5) * t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) ≤ 9 / 8)) ht.le
    linarith

/-- **Reduction of CMP 102b (164) to the kernel bound (161), the data bounds (160) and (155), the
count (162) and the choice (163)** (F.md:117–153; rs29 §3): let a read-out `v` of `HB` satisfy the
first line of (161), `v ≤ ∑_c e^{-δ₀ D_c} ℓ_c⁻¹ b_c` over the sources `c` (`b_c` the data `|B(c)|`,
`D_c ≥ 0` the distance of `c` from the observation point, `ℓ_c > 0` its scale), with on the inner
sources (the two innermost layers of the cube) `b_c ≤ K₀ M_Δ (D_c + 1) ε₁` ((160) after
`2 d² + |c - y| ≤ 3 d² M_Δ (D_c + 1)`) and on the other sources `b_c ≤ K₀ M_Δ (D_c + 1) ε₀` with
the collar `ρ ≤ D_c` ((155) after `M ≤ M_Δ (D_c + 1)`). If the count (162)
`∑_c ℓ_c⁻¹ (D_c + 1) e^{-δ₀ D_c / 2} ≤ S` holds, `B₃ = 4 K₀ S` and (163)
`B₃ e^{-δ₀ ρ / 2} ≤ 1/2`, then (164): `v ≤ ¼ M_Δ max {B₃ ε₁, ½ ε₀}`. The count is
`sum_inv_mul_exp_le_of_le_layerScale` (`MultiscaleObservation`); the read-outs of the carrier's
flat multiscale `H` are such `v` (L4: `norm_towerFlatVariationalH_apply_le_sum_of_kernel` and
`exists_le_quarter_mul_max_towerFlatVariationalH`, `TowerFlatVariationalHQuarter`). -/
theorem le_quarter_mul_max_of_kernel_sum {σ : Type*} (s : Finset σ) (inner : σ → Prop)
    (D ℓ b : σ → ℝ) {v K₀ δ₀ ρ MΔ ε₀ ε₁ S B₃ : ℝ} (hK₀ : 0 ≤ K₀)
    (hδ₀ : 0 ≤ δ₀) (hMΔ : 0 ≤ MΔ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hℓ : ∀ c ∈ s, 0 < ℓ c) (hD : ∀ c ∈ s, 0 ≤ D c)
    (hv : v ≤ ∑ c ∈ s, Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * b c)
    (hin : ∀ c ∈ s, inner c → b c ≤ K₀ * MΔ * (D c + 1) * ε₁)
    (hout : ∀ c ∈ s, ¬ inner c → b c ≤ K₀ * MΔ * (D c + 1) * ε₀ ∧ ρ ≤ D c)
    (hS : ∑ c ∈ s, (ℓ c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c))) ≤ S)
    (hB₃ : B₃ = 4 * K₀ * S) (h163 : B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2) :
    v ≤ 1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) := by
  set m := max ε₁ (Real.exp (-(δ₀ / 2 * ρ)) * ε₀) with hm
  have hm0 : 0 ≤ m := le_max_of_le_left hε₁
  have hterm : ∀ c ∈ s, Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * b c ≤
      K₀ * MΔ * m * ((ℓ c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c)))) := by
    intro c hc
    have hℓ0 : 0 ≤ (ℓ c)⁻¹ := inv_nonneg.2 (hℓ c hc).le
    have hDc := hD c hc
    have hE : 0 ≤ Real.exp (-(δ₀ / 2 * D c)) := (Real.exp_pos _).le
    have hsplit : Real.exp (-(δ₀ * D c)) =
        Real.exp (-(δ₀ / 2 * D c)) * Real.exp (-(δ₀ / 2 * D c)) := by
      rw [← Real.exp_add]
      ring_nf
    have hKD : 0 ≤ K₀ * MΔ * (D c + 1) := by positivity
    by_cases hc' : inner c
    · have h1 := hin c hc hc'
      have hE1 : Real.exp (-(δ₀ * D c)) ≤ Real.exp (-(δ₀ / 2 * D c)) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * b c
          ≤ Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1) * ε₁) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ Real.exp (-(δ₀ / 2 * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1) * m) := by
            gcongr
            exact le_max_left _ _
        _ = K₀ * MΔ * m * ((ℓ c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c)))) := by ring
    · obtain ⟨h1, hρ⟩ := hout c hc hc'
      have hE2 : Real.exp (-(δ₀ / 2 * D c)) ≤ Real.exp (-(δ₀ / 2 * ρ)) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * b c
          ≤ Real.exp (-(δ₀ * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1) * ε₀) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (-(δ₀ / 2 * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1)) *
            (Real.exp (-(δ₀ / 2 * D c)) * ε₀) := by rw [hsplit]; ring
        _ ≤ Real.exp (-(δ₀ / 2 * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1)) *
            (Real.exp (-(δ₀ / 2 * ρ)) * ε₀) := by gcongr
        _ ≤ Real.exp (-(δ₀ / 2 * D c)) * (ℓ c)⁻¹ * (K₀ * MΔ * (D c + 1)) * m := by
            gcongr
            exact le_max_right _ _
        _ = K₀ * MΔ * m * ((ℓ c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c)))) := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun c hc ↦ mul_nonneg (inv_nonneg.2 (hℓ c hc).le)
    (mul_nonneg (by linarith [hD c hc]) (Real.exp_pos _).le)).trans hS
  have hB0 : 0 ≤ B₃ := by rw [hB₃]; positivity
  have hv' : v ≤ K₀ * MΔ * m * S :=
    hv.trans (hsum.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
  have hB : B₃ * m ≤ max (B₃ * ε₁) (ε₀ / 2) := by
    rcases le_total ε₁ (Real.exp (-(δ₀ / 2 * ρ)) * ε₀) with h | h
    · rw [hm, max_eq_right h]
      have : B₃ * (Real.exp (-(δ₀ / 2 * ρ)) * ε₀) ≤ 1 / 2 * ε₀ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h163 hε₀
      exact this.trans (le_trans (le_of_eq (by ring)) (le_max_right _ _))
    · rw [hm, max_eq_left h]
      exact le_max_left _ _
  calc v ≤ K₀ * MΔ * m * S := hv'
    _ = 1 / 4 * MΔ * (B₃ * m) := by rw [hB₃]; ring
    _ ≤ 1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) :=
        mul_le_mul_of_nonneg_left hB (by positivity)

omit [DecidableEq X] [Fintype ι] [LinearOrder ι] in
/-- **The covariant gradient is additive** in the field, at a unitary background. -/
theorem covariantGrad_add (ξ : ℝ) (W : LatticeLink X ι → unitary A) (f g : LatticeLink X ι → A)
    (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ W (f + g) ν l = covariantGrad e ξ W f ν l + covariantGrad e ξ W g ν l := by
  simp only [covariantGrad_apply, Pi.add_apply, mul_add, add_mul, ← smul_add]
  congr 1
  abel

/-- **Reduction of the one step of [CMP 102b, Proposition 8] to the decomposition (159) with the
bounds (164) and (165)** (F.md:155–171): let `b > 0` (`b = B₃ ε₁`), `0 ≤ ε₀ ≤ a₅` with
`16 C_q a₅ ≤ 1` (the choice of rs29 §7.3 for the printed (166)), `20 d a₅ ≤ 1`, `5 a₅ ≤ 1`
(F.md:167: "for `ε'` small"), and `U` in the class at `ε₀`. Put `t = max {b, ½ ε₀}`. If `b < ε₀`,
assume that at every link `l` and every plaquette `p` meeting `Y` a gauge transform of `U` is the
flat twist `e^{i (Y_H + Y_R)}` (CMP 102b (159): `U₁ = e^{i η A}`, `η A = η HB + η (A₁ - HD(A₁ +
HB))`) with, at the layer spacing `s` of `l` or `p`, the bound (164) on `Y_H` (`|HB|`, `|∇HB|`,
`|∂*∂HB| < ¼ t` in the units of the layer) and the quadratic bound (165) `C_q ε₀²` on `Y_R`, on a
set `Ξ` containing the stencil of `l` (rs29 LOCAL-STENCIL). Then `U` lies in the class at `t`
(F.md:171: "`U_k` belongs to the space (2) with `max {B₃ ε₁, ½ ε₀}` instead of `ε₀`"). If
`b ≥ ε₀` the class at `ε₀` is contained in the class at `t`. The amplitude of (167) is
`¼ t + C_q ε₀² ≤ 3 t / 8` (`quarterAmplitude_bounds`), and
`mem_domainRegularSet_of_flatRepresentatives` concludes. For a critical configuration and `Ω₀` a
large torus, (164) and (165) are
`LargeField.exists_decomposed_localFlatRepresentatives_of_isCriticalConfiguration`
(`…LargeField.CriticalRegularityTorus`). -/
theorem mem_domainRegularSet_max_of_decomposedRepresentatives {L k : ℕ} (hL : 0 < L)
    {Ω : ℕ → Finset X} {Y : Set X} {U : LatticeLink X ι → unitary A} {b ε₀ a₅ Cq : ℝ}
    (hb : 0 < b) (hε₀ : 0 ≤ ε₀) (hε₀a : ε₀ ≤ a₅) (hCq : 0 ≤ Cq) (hq : 16 * (Cq * a₅) ≤ 1)
    (hd : 20 * Fintype.card ι * a₅ ≤ 1) (h5 : 5 * a₅ ≤ 1)
    (hU : U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k Y)
    (hrep : b < ε₀ →
      (∀ l : LatticeLink X ι, l.Meets e Y →
        ∃ (u : X → unitary A) (YH YR : LatticeLink X ι → selfAdjoint A) (Ξ : Set X),
          (∀ p : LatticePlaquette X ι, l ∈ p.links e → ∀ l' ∈ p.links e,
            gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
              twistField 1 (YH + YR) l') ∧
          (∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
            l.site + e l.dir - e ν ∈ Ξ) ∧
          (∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
            ‖(YH l' : A)‖ ≤ max b (ε₀ / 2) / 4 * levelSpacing L (linkLayer e k Ω l) ∧
            ‖(YR l' : A)‖ ≤ Cq * ε₀ ^ 2 * levelSpacing L (linkLayer e k Ω l)) ∧
          (∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
            ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (YH l : A)) ν l'‖ ≤
              max b (ε₀ / 2) / 4 * levelSpacing L (linkLayer e k Ω l) ^ 2 ∧
            ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (YR l : A)) ν l'‖ ≤
              Cq * ε₀ ^ 2 * levelSpacing L (linkLayer e k Ω l) ^ 2) ∧
          ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1 (fun l ↦ (YH l : A)) l‖ ≤
            max b (ε₀ / 2) / 4 * levelSpacing L (linkLayer e k Ω l) ^ 3 ∧
          ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1 (fun l ↦ (YR l : A)) l‖ ≤
            Cq * ε₀ ^ 2 * levelSpacing L (linkLayer e k Ω l) ^ 3) ∧
      ∀ p : LatticePlaquette X ι, p.Meets e Y →
        ∃ (u : X → unitary A) (YH YR : LatticeLink X ι → selfAdjoint A),
          (∀ l' ∈ p.links e, gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
            twistField 1 (YH + YR) l') ∧
          (∀ l' ∈ p.links e,
            ‖(YH l' : A)‖ ≤ max b (ε₀ / 2) / 4 * levelSpacing L (plaquetteLayer e k Ω p) ∧
            ‖(YR l' : A)‖ ≤ Cq * ε₀ ^ 2 * levelSpacing L (plaquetteLayer e k Ω p)) ∧
          (∀ ν ∈ ({p.dir1, p.dir2} : Finset ι), ∀ μ ∈ ({p.dir1, p.dir2} : Finset ι), ν ≠ μ →
            ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (YH l : A)) ν
              ⟨p.site, μ⟩‖ ≤ max b (ε₀ / 2) / 4 * levelSpacing L (plaquetteLayer e k Ω p) ^ 2 ∧
            ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (YR l : A)) ν
              ⟨p.site, μ⟩‖ ≤ Cq * ε₀ ^ 2 * levelSpacing L (plaquetteLayer e k Ω p) ^ 2)) :
    U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ max b (ε₀ / 2))
      (fun _ ↦ max b (ε₀ / 2)) Ω k Y := by
  rcases le_or_gt ε₀ b with hbe | hbe
  · exact domainRegularSet_mono (fun _ ↦ hbe.trans (le_max_left _ _))
      (fun _ ↦ hbe.trans (le_max_left _ _)) Y hU
  obtain ⟨hl, hp⟩ := hrep hbe
  set t := max b (ε₀ / 2) with ht_def
  have ht : 0 < t := hb.trans_le (le_max_left _ _)
  have htε : t ≤ ε₀ := max_le hbe.le (by linarith)
  have hε₀t : ε₀ ≤ 2 * t := by linarith [le_max_right b (ε₀ / 2)]
  have hq' : 16 * (Cq * ε₀) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε₀a hCq) (by norm_num)).trans hq
  have hd' : 20 * (Fintype.card ι : ℝ) * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left (htε.trans hε₀a) (by positivity)).trans hd
  obtain ⟨ha1, hlink, hplaq⟩ := quarterAmplitude_bounds (Nat.cast_nonneg _) ht hε₀ hε₀t hCq hq'
    hd' (by linarith)
  have hcoe (YH YR : LatticeLink X ι → selfAdjoint A) :
      (fun l ↦ ((YH + YR) l : A)) = (fun l ↦ (YH l : A)) + fun l ↦ (YR l : A) := by
    funext l
    simp
  have hsum {x c₁ c₂ : ℝ} {v w : A} (hv : ‖v‖ ≤ c₁ * x) (hw : ‖w‖ ≤ c₂ * x) :
      ‖v + w‖ ≤ (c₁ + c₂) * x := (norm_add_le v w).trans (by linarith)
  refine mem_domainRegularSet_of_flatRepresentatives e hL (a := t / 4 + Cq * ε₀ ^ 2) ha1 hlink
    hplaq (fun l hlY ↦ ?_) (fun p hpY ↦ ?_)
  · obtain ⟨u, YH, YR, Ξ, heq, hΞ, hY, hg, hc₁, hc₂⟩ := hl l hlY
    refine ⟨u, YH + YR, Ξ, heq, hΞ, fun l' h ↦ ?_, fun ν l' h ↦ ?_, ?_⟩
    · exact hsum (hY l' h).1 (hY l' h).2
    · rw [hcoe, covariantGrad_add]
      exact hsum (hg ν l' h).1 (hg ν l' h).2
    · rw [hcoe, curlAdjointCurl_add]
      exact hsum hc₁ hc₂
  · obtain ⟨u, YH, YR, heq, hY, hg⟩ := hp p hpY
    have h12 : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
    refine ⟨u, YH + YR, heq, fun l' h ↦ hsum (hY l' h).1 (hY l' h).2, ?_, ?_⟩
    · rw [hcoe, covariantGrad_add]
      have h := hg p.dir1 (by simp) p.dir2 (by simp) h12
      exact hsum h.1 h.2
    · rw [hcoe, covariantGrad_add]
      have h := hg p.dir2 (by simp) p.dir1 (by simp) h12.symm
      exact hsum h.1 h.2

end Representatives

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **Reduction of [CMP 102b, Proposition 8] to its one step** (F.md:173; the halving reset
F.md:171 proved, `IsCriticalConfiguration.mem_of_halving`): for a domain sequence `Ω` with data
`Φ` of the domains after `k` steps, the classes `𝔘_m` of a sequence `Ωr` (CMP 102b (6), (8);
`Ωr = truncatedDomains Ω k`, `m = k` in the lgt leaf, `Ωr = Ω`, `m = k` in `h₈` of
`exists_isMinimalConfiguration_of_step`), `b = B₃ ε₁ > 0` and `a₅`: if (the one step,
F.md:3–171; for `Ω₀` a large torus `exists_mem_domainRegularSet_max_of_isCriticalConfiguration`)
every critical configuration of the action (5) on `Ω₀` in the space (6) at `ε₀ ≤ a₅` with the data
`Φ` lies in `𝔘_m({Ωr_j}, max {B₃ ε₁, ½ ε₀})`, then
every critical configuration of (5) in (6) at `ε₀ ≤ a₅` with the data `Φ` lies in the space (8),
`𝔘_m({Ωr_j}, B₃ ε₁)`. The data condition (7) of the source enters only the one step. -/
theorem mem_domainRegularSet_of_isCriticalConfiguration_of_halving
    {Ω Ωr : ℕ → Finset (ι → ZMod (towerSize L N K))} {k m : ℕ}
    {Φ : MixedField ι n L N K (truncatedDomains Ω k)} {b a₅ : ℝ} (hb : 0 < b)
    (hstep : ∀ ε₀ ≤ a₅, ∀ U : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ωr m
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U →
      U ∈ (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ max b (ε₀ / 2)) (fun _ ↦ max b (ε₀ / 2)) Ωr m
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ a₅) {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
      (mixedData (truncatedDomains Ω k))
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ωr m
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U) :
    U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ b) (fun _ ↦ b) Ωr m
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField := by
  have hR : Monotone fun ε : ℝ ↦ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
      (fun _ ↦ ε) (fun _ ↦ ε) Ωr m
      (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField :=
    fun _ _ h ↦ Set.preimage_mono (domainRegularSet_mono (fun _ ↦ h) (fun _ ↦ h) _)
  exact IsCriticalConfiguration.mem_of_halving hR hb hstep hε₀ hU

/-- **Reduction of the existence clause of [CMP 102b, Thm 1] to Proposition 7 (second clause) and
the one step of Proposition 8** (Divergences E0-INTERFACE, E2-ROUTE, T1-H8-FORM):
`exists_isMinimalConfiguration_of_step_of_separated` with its hypothesis `h₈` (Proposition 8 as
printed, F.md:173) discharged by the halving reset
(`mem_domainRegularSet_of_isCriticalConfiguration_of_halving`, F.md:171) from the one step
(F.md:3–171): at depth `k + 1 ≤ K` and `e ∈ {Cε₁, ε₁}`, `C = 1 + 4 (1 + π) (2 (d + 1) L)²`, every
critical configuration of (5) in (6) at `ε₀ ≤ a₅` with data `Φ` satisfying (7) at `e` lies in
`𝔘_{k+1}({Ω_j}, max {B₃ e, ½ ε₀})`; the source's `ε₀ ≤ a₅` at `ε₀ = B₅ e` is `ha₅`. For `Ω₀` a
large torus `h₇` is `exists_isDomainMinimiser_of_background_step` and `h₈` is
`exists_mem_domainRegularSet_max_of_isCriticalConfiguration`. -/
theorem exists_isMinimalConfiguration_of_step_of_separated_of_halving {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ B₅ a₅ : ℝ} (hε₁ : 0 < ε₁)
    (hB₁ : 1 ≤ B₃) (hB₄ : 4 * Fintype.card ι ≤ B₃) (hB : B₃ ≤ B₅)
    (h₇ : ∀ e C₁ : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∧
          C₁ = (L : ℝ) ^ 3 ∨
        e = ε₁ ∧ C₁ = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ →
      ∀ U₀ ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ C₁ * (B₃ * e)) (fun _ ↦ C₁ * (B₃ * e)) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField),
        mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ →
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) (truncatedDomains Ω (k + 1)) (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U)
    (ha₅ : ∀ e : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∨ e = ε₁ →
      B₅ * e ≤ a₅)
    (h₈ : ∀ e : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∨ e = ε₁ →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ → ∀ ε₀ ≤ a₅,
      ∀ U : LevelField ι n L N K,
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω (k + 1)))
          (((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω (k + 1)
            (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) Φ U →
        U ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ max (B₃ * e) (ε₀ / 2)) (fun _ ↦ max (B₃ * e) (ε₀ / 2)) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) :
    ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω (k + 1)) (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U := by
  have hB₃ : 0 < B₃ := by linarith
  refine exists_isMinimalConfiguration_of_step_of_separated hΩ hϱ hε₁ hB₁ hB₄ hB h₇
    fun e he k hk Φ hΦ U hU ↦ ?_
  have he0 : 0 < e := by
    rcases he with rfl | rfl
    · positivity
    · exact hε₁
  exact mem_domainRegularSet_of_isCriticalConfiguration_of_halving (mul_pos hB₃ he0)
    (h₈ e he k hk Φ hΦ) (ha₅ e he) hU

end LargeField

end LatticeGauge
