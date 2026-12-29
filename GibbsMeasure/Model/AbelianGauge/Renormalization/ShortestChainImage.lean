/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AdjustedKernel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry

/-!
# The shortest face chain images

[RN1, §3.2, eq:rg-chain-homomorphism]: on a small polymer `X` the chain homomorphism `Θ_{X,B}`
sends an ordinary leg `ψ(x)` to the mean over the sites `x̃` over `X` and over the shortest face
chains `(□₀, …, □ₙ)` of cubes of `X` from the cube of `x` to that of `x̃` of the chain images
`U_{n+2} ψ(x̃) - ∑_{p_i ≠ p_{i+1}} U_i d_X(p_i, p_{i+1})^α χ(p_i, p_{i+1})`, with the points
`p₀ = x`, `p_{i+1} = (z_i, g)` (the centre of `□_i` with the label of `x`), `p_{n+2} = x̃` and the
partial transports `U_i = ∏_{j<i} u_B(p_j, p_{j+1})`; barred legs use `u_B⁻¹` and `χ̄`.

* `faceChains`, `chainLength`, `shortestChains`: the face chains of `n` steps inside `X`, their
  least length and the shortest ones; `shortestChains_nonempty` on a face-connected polymer,
  `chainLength_le_dist` and `chainLength_add_three_le` ([RN1, eq:rg-chain-length]:
  `n + 3 ≤ 3 c_X L` on a small polymer of the cube wall graph).
* `chainPoint`, `chainOf`: the points and the transport chain of a face chain;
  `IsChainPair`, `isChainPair_chainPoint`: consecutive points are a site and the centre of its cube,
  the centres of two face-adjacent cubes of `X`, or a centre and a site of the last cube.
* `meanImage`: the mean of the chain images; `chainImg`: the generator images of `Θ_{X,B}` (the
  identity on the other generators).
* The properties used by the adjustment (`adjustFamily`) and the contraction
  (`activityNorm_reblockFamily_adjustFamily_remainderFamily_le`):
  - `ordinaryProj_chainImg_ψ`, `ordinaryProj_chainImg_ψb` (`himg`, `himgb`): at a connection
    with unit transports the projected images are `σ_v ψ_av`, `σ_v ψ̄_av`;
  - `mem_legs_of_chainImg_apply_ne_zero` (`hloc`);
  - `weightedCoeffNorm_ι_chainImg_le` (`hnorm`, [RN1, eq:rg-adjustment-norm]): inflation at most
    `e (1 + 1/30)` from `|u^{±1}| ≤ e^{t₀}`, `|d^α| ≤ d`, `n + 3 ≤ L_c`, `L_c t₀ ≤ 1` and
    `L_c d h₂ ≤ h/30`;
  - `gaugeSubst_chainImg` (`hgauge`): the transports telescope to the phases of the endpoints;
  - `differentiableOn_chainImg_apply` (`han`).

The transport `u_B(p, p')` (the exponential of the mean of `B` over the six coordinate-order
paths, [RN1, §2.1]), the Hölder weights `d_X^α`, the cube centres and the pair generators are
parameters; their properties enter as hypotheses on the chain pairs (`IsChainPair`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`U_B`, `d_X`), §2.2 (admissible pairs), §3.2 (eq:rg-chain-length,
  eq:rg-chain-homomorphism, eq:rg-adjustment-norm).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### Shortest face chains -/

section Chains

variable {C : Type*} [Fintype C] [DecidableEq C] (Gc : SimpleGraph C) [DecidableRel Gc.Adj]

/-- **The face chains** `(□₀, …, □ₙ)` of `n` steps inside `X` from `a` to `b`. -/
def faceChains (X : Finset C) (a b : C) (n : ℕ) : Finset (Fin (n + 1) → C) :=
  univ.filter fun f ↦ f 0 = a ∧ f (Fin.last n) = b ∧ (∀ i, f i ∈ X) ∧
    ∀ i : Fin n, Gc.Adj (f i.castSucc) (f i.succ)

/-- **The length of the shortest face chains** inside `X` from `a` to `b`. -/
def chainLength (X : Finset C) (a b : C) : ℕ :=
  sInf {n | (faceChains Gc X a b n).Nonempty}

/-- **The shortest face chains** inside `X` from `a` to `b` ([RN1, §3.2]). -/
def shortestChains (X : Finset C) (a b : C) : Finset (Fin (chainLength Gc X a b + 1) → C) :=
  faceChains Gc X a b (chainLength Gc X a b)

variable {Gc}

theorem mem_faceChains {X : Finset C} {a b : C} {n : ℕ} {f : Fin (n + 1) → C} :
    f ∈ faceChains Gc X a b n ↔ f 0 = a ∧ f (Fin.last n) = b ∧ (∀ i, f i ∈ X) ∧
      ∀ i : Fin n, Gc.Adj (f i.castSucc) (f i.succ) := by
  simp [faceChains]

/-- A walk inside `X` gives a face chain of its length. -/
theorem faceChains_nonempty_of_walk {X : Finset C} {a b : C} (ha : a ∈ X) (hb : b ∈ X)
    (p : (Gc.induce (X : Set C)).Walk ⟨a, ha⟩ ⟨b, hb⟩) :
    (faceChains Gc X a b p.length).Nonempty := by
  refine ⟨fun i ↦ (p.getVert i).1, mem_faceChains.2 ⟨?_, ?_, fun i ↦ (p.getVert i).2,
    fun i ↦ ?_⟩⟩
  · simp [p.getVert_zero]
  · simp [p.getVert_length]
  · have h := SimpleGraph.induce_adj.1 (p.adj_getVert_succ (i := i) i.isLt)
    simpa [Fin.val_succ] using h

/-- **A face-connected polymer has shortest face chains** between any two of its cubes. -/
theorem shortestChains_nonempty {X : Finset C} (hX : (Gc.induce (X : Set C)).Connected)
    {a b : C} (ha : a ∈ X) (hb : b ∈ X) : (shortestChains Gc X a b).Nonempty :=
  Nat.sInf_mem (s := {n | (faceChains Gc X a b n).Nonempty})
    ⟨_, faceChains_nonempty_of_walk ha hb (hX.preconnected ⟨a, ha⟩ ⟨b, hb⟩).some⟩

/-- **The shortest chains are not longer than the graph distance inside `X`.** -/
theorem chainLength_le_dist {X : Finset C} (hX : (Gc.induce (X : Set C)).Connected) {a b : C}
    (ha : a ∈ X) (hb : b ∈ X) :
    chainLength Gc X a b ≤ (Gc.induce (X : Set C)).dist ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨p, hp⟩ := hX.exists_walk_length_eq_dist ⟨a, ha⟩ ⟨b, hb⟩
  rw [← hp]
  exact Nat.sInf_le (faceChains_nonempty_of_walk ha hb p)

end Chains

open SimpleGraph in
/-- **The chain length of a small polymer** ([RN1, eq:rg-chain-length]): for a wall-connected
polymer of `(ℤ/N)³` with `d_M(X) ≤ L`, `L ≥ 1`, the shortest face chains have `n + 3 ≤ 3 c_X L`
steps. -/
theorem chainLength_add_three_le {N : ℕ} [NeZero N]
    [DecidableRel (cubeWallGraph (Fin 3) (ZMod N)).Adj]
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {L : ℝ} (hL : 1 ≤ L) (hsmall : Polymer.size N X ≤ L) {a b : Fin 3 → ZMod N} (ha : a ∈ X)
    (hb : b ∈ X) :
    (chainLength (cubeWallGraph (Fin 3) (ZMod N)) X a b : ℝ) + 3 ≤ 3 * Polymer.sizeConst * L := by
  have h1 : (chainLength (cubeWallGraph (Fin 3) (ZMod N)) X a b : ℝ) ≤
      (((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).dist ⟨a, ha⟩ ⟨b, hb⟩
        : ℕ) := by
    exact_mod_cast chainLength_le_dist hX ha hb
  linarith [Polymer.dist_add_three_le hX hL hsmall ⟨a, ha⟩ ⟨b, hb⟩]

/-! ### The chain images -/

section Image

variable {C V G : Type*} [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G] [LinearOrder G]
  [DecidableEq G]

/-- **The points of a face chain** ([RN1, §3.2]): `p₀ = v`, `p_{i+1} = ctr □_i v` (the centre of
`□_i` with the label of `v`) for `i ≤ n`, and `p_{n+2} = v'`. -/
def chainPoint (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) (i : ℕ) : V :=
  if i = 0 then v else if h : i - 1 < n + 1 then ctr (f ⟨i - 1, h⟩) v else v'

omit [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G] [LinearOrder G]
  [DecidableEq G] in
theorem chainPoint_zero (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) :
    chainPoint ctr f v v' 0 = v := ite_eq_left_iff.2 fun h ↦ absurd rfl h

omit [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G] [LinearOrder G]
  [DecidableEq G] in
theorem chainPoint_succ (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) {j : ℕ}
    (hj : j < n + 1) : chainPoint ctr f v v' (j + 1) = ctr (f ⟨j, hj⟩) v := by
  simp [chainPoint, hj]

omit [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G] [LinearOrder G]
  [DecidableEq G] in
theorem chainPoint_last (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) :
    chainPoint ctr f v v' (n + 2) = v' := by
  simp [chainPoint]

/-- **The transport chain of a face chain**: the transports `u(p_i, p_{i+1})` (one at coincident
points), the Hölder weights `d(p_i, p_{i+1})` (zero at coincident points), the Hölder legs
`σ(p_i) leg(p_i, p_{i+1})` and the final leg `σ(v') l`. The signs `σ` of the lift of `X` make
these the lifted legs `χ̃(p̃_i, p̃_{i+1})`, `ψ̃(ṽ')` on the torus generators ([RN1, §2.2]: pair
generators take the sign of the translation of their first point). -/
def chainOf (sg : V → ℂ) (tr : V → V → ℂ) (dα : V → V → ℝ) (leg : V → V → G) (l : G)
    (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) : TransportChain (G → ℂ) where
  length := n + 2
  transport i := if chainPoint ctr f v v' i = chainPoint ctr f v v' (i + 1) then 1 else
    tr (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))
  weight i := if chainPoint ctr f v v' i = chainPoint ctr f v v' (i + 1) then 0 else
    (dα (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)) : ℂ)
  holder i := sg (chainPoint ctr f v v' i) •
    Pi.single (leg (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))) 1
  last := sg v' • Pi.single l 1

omit [Fintype C] [DecidableEq C] [LinearOrder G] [Fintype G] in
theorem chainOf_length (sg : V → ℂ) (tr : V → V → ℂ) (dα : V → V → ℝ) (leg : V → V → G)
    (l : G) (ctr : C → V → V) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) :
    (chainOf sg tr dα leg l ctr f v v').length = n + 2 := rfl

variable (Gc : SimpleGraph C) [DecidableRel Gc.Adj] (cube : V → C) (ctr : C → V → V)

/-- **The mean of the chain images** ([RN1, eq:rg-chain-homomorphism]) for the leg at `v`:
`σ_v Vol⁻¹ ∑_{v' over X} Mn [U_{n+2} σ_{v'} gen(v') - ∑ U_i d_i σ_{p_i} leg(p_i, p_{i+1})]`
(`Mn` the mean over the shortest chains), the paper's lifted image `Θψ(x̃)` on the torus
generators. -/
def meanImage (X : Finset C) (S : Finset V) (sg : V → ℂ) (tr : V → V → ℂ) (dα : V → V → ℝ)
    (leg : V → V → G) (gen : V → G) (v : V) : G → ℂ :=
  sg v • ((S.card : ℂ)⁻¹ • ∑ v' ∈ S,
    (((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
      ∑ f ∈ shortestChains Gc X (cube v) (cube v'),
        (chainOf sg tr dα leg (gen v') ctr f v v').image))

/-- **The chain pairs of `X`**: a site of a cube of `X` and the centre of its cube with its label,
the centres of two face-adjacent cubes of `X` with a common label, or a centre and a site of the
same cube of `X`. All six coordinate-order paths of such a pair stay in its one or two cubes, so
it is admissible for `X` ([RN1, §2.2, §3.2]). -/
def IsChainPair (X : Finset C) (a b : V) : Prop :=
  (cube a ∈ X ∧ b = ctr (cube a) a) ∨
    (∃ c ∈ X, ∃ c' ∈ X, Gc.Adj c c' ∧ ∃ w, a = ctr c w ∧ b = ctr c' w) ∨
      (cube b ∈ X ∧ ∃ w, a = ctr (cube b) w)

variable {Gc cube ctr}

/-- **Consecutive points of a face chain inside `X` are chain pairs of `X`.** -/
theorem isChainPair_chainPoint {X : Finset C} {v v' : V} {n : ℕ} {f : Fin (n + 1) → C}
    (hf : f ∈ faceChains Gc X (cube v) (cube v') n) {i : ℕ} (hi : i < n + 2) :
    IsChainPair Gc cube ctr X (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)) := by
  obtain ⟨h0, hn, hX, hadj⟩ := mem_faceChains.1 hf
  rcases i with _ | j
  · refine Or.inl ⟨?_, ?_⟩
    · rw [chainPoint_zero, ← h0]
      exact hX 0
    · rw [chainPoint_zero, chainPoint_succ ctr f v v' (Nat.succ_pos n), ← h0]
      rfl
  · rcases Nat.lt_or_ge j n with hj | hj
    · refine Or.inr (Or.inl ⟨f ⟨j, by omega⟩, hX _, f ⟨j + 1, by omega⟩, hX _, ?_, v,
        chainPoint_succ ctr f v v' (by omega), chainPoint_succ ctr f v v' (by omega)⟩)
      exact hadj ⟨j, hj⟩
    · have hjn : j = n := by omega
      subst hjn
      refine Or.inr (Or.inr ⟨?_, v, ?_⟩)
      · rw [show j + 1 + 1 = j + 2 from rfl, chainPoint_last, ← hn]
        exact hX _
      · rw [chainPoint_succ ctr f v v' (Nat.lt_succ_self _), show j + 1 + 1 = j + 2 from rfl,
          chainPoint_last, ← hn]
        rfl

omit [Fintype G] [LinearOrder G] in
/-- **The support of a chain image**: a nonzero coefficient is at the final leg or at a Hölder leg
of nonzero weight. -/
theorem TransportChain.image_apply_ne_zero (c : TransportChain (G → ℂ)) {l : G} {c₀ : ℂ}
    (hl : c.last = c₀ • Pi.single l 1) {lg : ℕ → G} {cs : ℕ → ℂ}
    (hh : ∀ i, c.holder i = cs i • Pi.single (lg i) 1) {g' : G} (h : c.image g' ≠ 0) :
    g' = l ∨ ∃ i < c.length, c.weight i ≠ 0 ∧ g' = lg i := by
  by_contra hc
  push Not at hc
  apply h
  have hl' : c.last g' = 0 := by rw [hl, Pi.smul_apply, Pi.single_eq_of_ne hc.1, smul_zero]
  simp only [TransportChain.image, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hl', mul_zero,
    zero_sub, Finset.sum_apply, neg_eq_zero]
  refine sum_eq_zero fun i hi ↦ ?_
  by_cases hw : c.weight i = 0
  · rw [hw, mul_zero, zero_mul]
  · rw [hh i, Pi.smul_apply, Pi.single_eq_of_ne (hc.2 i (mem_range.1 hi) hw), smul_zero,
      mul_zero]

omit [Fintype G] [LinearOrder G] in
/-- **The support of the mean of the chain images**: a nonzero coefficient is at a leg `gen v'`,
`v' ∈ S`, or at a Hölder leg of two distinct consecutive points of a shortest chain. -/
theorem exists_of_meanImage_apply_ne_zero {X : Finset C} {S : Finset V} {sg : V → ℂ}
    {tr : V → V → ℂ} {dα : V → V → ℝ} {leg : V → V → G} {gen : V → G} {v : V} {g' : G}
    (h : meanImage Gc cube ctr X S sg tr dα leg gen v g' ≠ 0) :
    ∃ v' ∈ S, g' = gen v' ∨ ∃ f ∈ shortestChains Gc X (cube v) (cube v'),
      ∃ i < chainLength Gc X (cube v) (cube v') + 2,
        chainPoint ctr f v v' i ≠ chainPoint ctr f v v' (i + 1) ∧
          g' = leg (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)) := by
  simp only [meanImage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  obtain ⟨v', hv', h1⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul
    (right_ne_zero_of_mul h))
  obtain ⟨f, hf, h2⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
  refine ⟨v', hv', ?_⟩
  rcases TransportChain.image_apply_ne_zero _ rfl (fun _ ↦ rfl) h2 with h3 | ⟨i, hi, hw, h3⟩
  · exact Or.inl h3
  · refine Or.inr ⟨f, hf, i, hi, fun he ↦ hw ?_, h3⟩
    simp only [chainOf, he, ↓reduceIte]

omit [Fintype G] [LinearOrder G] in
/-- **The projected mean at unit transports** ([RN1, §3.2]: at zero connection all `U_i^±` are
one): with the Hölder legs projected away, the mean of the chain images of the leg at `v` is
`σ_v Vol⁻¹ ∑_{v'} σ_{v'} π(gen v')` on a face-connected `X`. -/
theorem map_meanImage_of_transport_eq_one (π : (G → ℂ) →ₗ[ℂ] (G → ℂ)) {X : Finset C}
    (hX : (Gc.induce (X : Set C)).Connected) {S : Finset V} (hS : ∀ v' ∈ S, cube v' ∈ X)
    {v : V} (hv : cube v ∈ X) (sg : V → ℂ) {tr : V → V → ℂ} (htr : ∀ a b, tr a b = 1)
    (dα : V → V → ℝ) {leg : V → V → G} (hleg : ∀ a b, π (Pi.single (leg a b) 1) = 0)
    (gen : V → G) :
    π (meanImage Gc cube ctr X S sg tr dα leg gen v) =
      sg v • ((S.card : ℂ)⁻¹ • ∑ v' ∈ S, sg v' • π (Pi.single (gen v') 1)) := by
  simp only [meanImage, map_smul, map_sum]
  congr 2
  refine sum_congr rfl fun v' hv' ↦ ?_
  have hne := shortestChains_nonempty hX hv (hS v' hv')
  rw [sum_congr rfl fun f _ ↦ (show π (chainOf sg tr dα leg (gen v') ctr f v v').image =
      π (sg v' • Pi.single (gen v') 1) from TransportChain.map_image_of_transport_eq_one _ π
    (fun i _ ↦ by simp only [chainOf]; split_ifs <;> simp [htr])
    (fun i _ ↦ by simp only [chainOf]; rw [map_smul, hleg, smul_zero])),
    sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne'), one_smul, map_smul]

/-- `n⁻¹ (n B) ≤ B` for `B ≥ 0`. -/
theorem inv_natCast_mul_natCast_mul_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (n : ℝ)⁻¹ * (n * B) ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hB]
  · rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

omit [DecidableEq G] in
/-- **The norm of the mean**: unimodular signs and chain images of norm at most `B₀` give a mean
of norm at most `B₀`. -/
theorem weightedCoeffNorm_ι_meanImage_le {w : G → ℝ} (hw : 0 ≤ w) [DecidableEq G]
    {X : Finset C} {S : Finset V} {sg : V → ℂ} (hsg : ∀ a, ‖sg a‖ = 1) {tr : V → V → ℂ}
    {dα : V → V → ℝ} {leg : V → V → G} {gen : V → G} {v : V} {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hc : ∀ v' ∈ S, ∀ f ∈ shortestChains Gc X (cube v) (cube v'),
      weightedCoeffNorm (Pi.basisFun ℂ G) w
        (ι ℂ (chainOf sg tr dα leg (gen v') ctr f v v').image) ≤ B₀) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (meanImage Gc cube ctr X S sg tr dα leg gen v)) ≤
      B₀ := by
  simp only [meanImage, map_smul, map_sum]
  refine (weightedCoeffNorm_smul_le hw _ _).trans ?_
  rw [hsg, one_mul]
  refine (weightedCoeffNorm_smul_le hw _ _).trans ?_
  rw [norm_inv, Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (weightedCoeffNorm_sum_le hw _ _) (by positivity))
    ?_
  have hv' : ∀ v' ∈ S, weightedCoeffNorm (Pi.basisFun ℂ G) w
      (((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
        ∑ f ∈ shortestChains Gc X (cube v) (cube v'),
          ι ℂ (chainOf sg tr dα leg (gen v') ctr f v v').image) ≤ B₀ := by
    intro v' hv'
    refine (weightedCoeffNorm_smul_le hw _ _).trans ?_
    rw [norm_inv, Complex.norm_natCast]
    calc _ ≤ ((shortestChains Gc X (cube v) (cube v')).card : ℝ)⁻¹ *
          ∑ f ∈ shortestChains Gc X (cube v) (cube v'), B₀ :=
          mul_le_mul_of_nonneg_left ((weightedCoeffNorm_sum_le hw _ _).trans
            (sum_le_sum fun f hf ↦ hc v' hv' f hf)) (by positivity)
      _ = ((shortestChains Gc X (cube v) (cube v')).card : ℝ)⁻¹ *
          ((shortestChains Gc X (cube v) (cube v')).card * B₀) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ B₀ := inv_natCast_mul_natCast_mul_le _ hB₀
  calc _ ≤ (S.card : ℝ)⁻¹ * ∑ v' ∈ S, B₀ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hv') (by positivity)
    _ = (S.card : ℝ)⁻¹ * (S.card * B₀) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ B₀ := inv_natCast_mul_natCast_mul_le _ hB₀

omit [Fintype G] [LinearOrder G] in
/-- **The partial transports of a gauge-transformed chain**: if the transports change by
`θ(p_i) θ(p_{i+1})⁻¹` at distinct consecutive points, the partial transports change by
`θ(p₀) θ(p_i)⁻¹`. -/
theorem partialTransport_chainOf_gauge (sg : V → ℂ) {tr tr' : V → V → ℂ} (dα : V → V → ℝ)
    (leg : V → V → G) (l : G) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) {θ : V → ℂ}
    (hθ : ∀ a, θ a ≠ 0)
    (htr : ∀ i < n + 2, chainPoint ctr f v v' i ≠ chainPoint ctr f v v' (i + 1) →
      tr' (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)) =
        θ (chainPoint ctr f v v' i) * (θ (chainPoint ctr f v v' (i + 1)))⁻¹ *
          tr (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))) :
    ∀ i ≤ n + 2, (chainOf sg tr' dα leg l ctr f v v').partialTransport i =
      θ v * (θ (chainPoint ctr f v v' i))⁻¹ *
        (chainOf sg tr dα leg l ctr f v v').partialTransport i
  | 0, _ => by
    simp [TransportChain.partialTransport, chainPoint_zero, hθ v]
  | i + 1, hi => by
    rw [TransportChain.partialTransport_succ, TransportChain.partialTransport_succ,
      partialTransport_chainOf_gauge sg dα leg l f v v' hθ htr i (by omega)]
    simp only [chainOf]
    by_cases he : chainPoint ctr f v v' i = chainPoint ctr f v v' (i + 1)
    · simp only [he, ↓reduceIte, mul_one]
    · simp only [he, ↓reduceIte, htr i (by omega) he]
      have h1 := hθ (chainPoint ctr f v v' i)
      field_simp

/-- **A diagonal substitution by the endpoint phases intertwines the chain images**: if the
legs `gen a`, `leg a b` carry the phase `θ a` and the transports change by
`θ(p_i) θ(p_{i+1})⁻¹`, then substituting the gauge-transformed image gives `θ(v)` times the
image. -/
theorem monomialSubst_image_chainOf (sg : V → ℂ) {tr tr' : V → V → ℂ} (dα : V → V → ℝ)
    (leg : V → V → G)
    (gen : V → G) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) {θ : V → ℂ} (hθ : ∀ a, θ a ≠ 0)
    {lam : G → ℂ} (hgen : ∀ a, lam (gen a) = θ a) (hleg : ∀ a b, lam (leg a b) = θ a)
    (htr : ∀ i < n + 2, chainPoint ctr f v v' i ≠ chainPoint ctr f v v' (i + 1) →
      tr' (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)) =
        θ (chainPoint ctr f v v' i) * (θ (chainPoint ctr f v v' (i + 1)))⁻¹ *
          tr (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))) :
    monomialSubst (Equiv.refl G) lam (chainOf sg tr' dα leg (gen v') ctr f v v').image =
      θ v • (chainOf sg tr dα leg (gen v') ctr f v v').image := by
  have hP := partialTransport_chainOf_gauge sg dα leg (gen v') f v v' hθ htr
  have hs : ∀ g : G, monomialSubst (Equiv.refl G) lam (Pi.single g 1) =
      lam g • Pi.single g 1 := fun g ↦ by
    simpa [Pi.basisFun_apply] using monomialSubst_basisFun (Equiv.refl G) lam g
  set c' := chainOf sg tr' dα leg (gen v') ctr f v v' with hc'
  set c := chainOf sg tr dα leg (gen v') ctr f v v' with hc
  show monomialSubst (Equiv.refl G) lam (c'.partialTransport (n + 2) •
      (sg v' • Pi.single (gen v') 1) -
      ∑ i ∈ range (n + 2), (c'.partialTransport i * c.weight i) •
        (sg (chainPoint ctr f v v' i) •
          Pi.single (leg (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))) 1)) =
    θ v • (c.partialTransport (n + 2) • (sg v' • Pi.single (gen v') 1) -
      ∑ i ∈ range (n + 2), (c.partialTransport i * c.weight i) •
        (sg (chainPoint ctr f v v' i) •
          Pi.single (leg (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1))) 1))
  rw [map_sub, map_smul, map_smul, map_sum, hs, hgen, hP _ le_rfl, chainPoint_last, smul_sub,
    Finset.smul_sum]
  congr 1
  · simp only [smul_smul]
    congr 1
    have := hθ v'
    field_simp
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, map_smul, hs, hleg, hP i (mem_range.1 hi).le]
    simp only [smul_smul]
    congr 1
    have := hθ (chainPoint ctr f v v' i)
    field_simp

omit [Fintype G] [LinearOrder G] [Fintype C] [DecidableEq C] in
/-- **The partial transports are differentiable in the connection** when the transports of
distinct consecutive points are. -/
theorem differentiableOn_partialTransport_chainOf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {tr : E → V → V → ℂ}
    (htr : ∀ a b, a ≠ b → DifferentiableOn ℂ (fun ζ ↦ tr ζ a b) U) (dα : V → V → ℝ)
    (sg : V → ℂ) (leg : V → V → G) (l : G) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) :
    ∀ i, DifferentiableOn ℂ
      (fun ζ ↦ (chainOf sg (tr ζ) dα leg l ctr f v v').partialTransport i) U
  | 0 => by simpa [TransportChain.partialTransport] using differentiableOn_const 1
  | i + 1 => by
    simp only [TransportChain.partialTransport_succ]
    refine (differentiableOn_partialTransport_chainOf htr dα sg leg l f v v' i).mul ?_
    simp only [chainOf]
    by_cases he : chainPoint ctr f v v' i = chainPoint ctr f v v' (i + 1)
    · simpa [he] using differentiableOn_const 1
    · simpa [he] using htr _ _ he

omit [Fintype G] [LinearOrder G] in
/-- **The coefficients of the mean are differentiable in the connection** when the transports of
distinct points are. -/
theorem differentiableOn_meanImage_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {tr : E → V → V → ℂ}
    (htr : ∀ a b, a ≠ b → DifferentiableOn ℂ (fun ζ ↦ tr ζ a b) U) (X : Finset C) (S : Finset V)
    (sg : V → ℂ) (dα : V → V → ℝ) (leg : V → V → G) (gen : V → G) (v : V) (g' : G) :
    DifferentiableOn ℂ (fun ζ ↦ meanImage Gc cube ctr X S sg (tr ζ) dα leg gen v g') U := by
  simp only [meanImage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, TransportChain.image,
    Pi.sub_apply, chainOf_length]
  refine ((DifferentiableOn.fun_sum fun v' _ ↦ ?_).const_mul _).const_mul _
  refine (DifferentiableOn.fun_sum fun f _ ↦ ?_).const_mul _
  refine (((differentiableOn_partialTransport_chainOf htr dα sg leg (gen v') f v v' _).mul_const
    _).sub (DifferentiableOn.fun_sum fun i _ ↦ ?_))
  exact ((differentiableOn_partialTransport_chainOf htr dα sg leg (gen v') f v v' i).mul_const
    _).mul_const _

omit [Fintype G] [LinearOrder G] in
/-- **The chain images evaluate to the starting leg** ([RN1, §3.2]: repeated substitution of the
covariant Hölder relations along a chain): if an evaluation `ev` satisfies, on the distinct chain
pairs of `X`, the torus Hölder relations
`ev gen(a) = u(a, b) σ(a) σ(b) ev gen(b) - d(a, b) ev leg(a, b)` (the lifted relation
`ψ̃(a) = u ψ̃(b) - d χ̃(a, b)` with `ψ̃ = σ ψ`, `χ̃(a, b) = σ(a) χ(a, b)`, `σ² = 1`), then the
mean of the chain images of the leg at `v ∈ S` evaluates to `ev gen(v)` on a face-connected
`X`. -/
theorem map_ι_meanImage {A : Type*} [Ring A] [Algebra ℂ A]
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) {X : Finset C}
    (hX : (Gc.induce (X : Set C)).Connected) {S : Finset V} (hS : ∀ v' ∈ S, cube v' ∈ X)
    {v : V} (hv : v ∈ S) {sg : V → ℂ} (hsg : ∀ a, sg a * sg a = 1) {tr : V → V → ℂ}
    {dα : V → V → ℝ} {leg : V → V → G} {gen : V → G}
    (hH : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ev (ι ℂ (Pi.single (gen a) 1)) = (tr a b * (sg a * sg b)) • ev (ι ℂ (Pi.single (gen b) 1)) -
        (dα a b : ℂ) • ev (ι ℂ (Pi.single (leg a b) 1))) :
    ev (ι ℂ (meanImage Gc cube ctr X S sg tr dα leg gen v)) = ev (ι ℂ (Pi.single (gen v) 1)) := by
  set F : (G → ℂ) →ₗ[ℂ] A := ev.toLinearMap ∘ₗ ι ℂ with hF
  have hFapp : ∀ x, F x = ev (ι ℂ x) := fun x ↦ rfl
  -- every chain image evaluates to `σ(v) ev gen(v)`
  have hchain : ∀ v' ∈ S, ∀ c ∈ shortestChains Gc X (cube v) (cube v'),
      ev (ι ℂ (chainOf sg tr dα leg (gen v') ctr c v v').image) =
        sg v • ev (ι ℂ (Pi.single (gen v) 1)) := by
    intro v' hv' c hc
    have h := (chainOf sg tr dα leg (gen v') ctr c v v').map_image (f := F)
      (a := fun i ↦ sg (chainPoint ctr c v v' i) •
        ev (ι ℂ (Pi.single (gen (chainPoint ctr c v v' i)) 1)))
      (v := sg v • Pi.single (gen v) 1) ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [hFapp, hFapp, map_smul, map_smul] at h
      exact h
    · simp only [hFapp, map_smul, chainPoint_zero]
    · simp only [hFapp, map_smul, chainOf, chainPoint_last]
    · rw [chainOf_length] at hi
      have hpi := isChainPair_chainPoint (ctr := ctr) hc hi
      show sg (chainPoint ctr c v v' i) • ev (ι ℂ (Pi.single (gen (chainPoint ctr c v v' i)) 1)) =
        (chainOf sg tr dα leg (gen v') ctr c v v').transport i •
          (sg (chainPoint ctr c v v' (i + 1)) •
            ev (ι ℂ (Pi.single (gen (chainPoint ctr c v v' (i + 1))) 1))) -
        (chainOf sg tr dα leg (gen v') ctr c v v').weight i •
          F ((chainOf sg tr dα leg (gen v') ctr c v v').holder i)
      simp only [chainOf, hFapp, map_smul]
      split_ifs with he
      · rw [he, one_smul, zero_smul, sub_zero]
      · rw [hH _ _ he hpi, smul_sub]
        simp only [smul_smul]
        congr 2
        · have h2 := hsg (chainPoint ctr c v v' i)
          linear_combination (tr (chainPoint ctr c v v' i) (chainPoint ctr c v v' (i + 1)) *
            sg (chainPoint ctr c v v' (i + 1))) * h2
        · ring
  have hS0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨v, hv⟩).ne'
  have hinner : ∀ v' ∈ S, (((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
      ∑ c ∈ shortestChains Gc X (cube v) (cube v'),
        ev (ι ℂ (chainOf sg tr dα leg (gen v') ctr c v v').image)) =
      sg v • ev (ι ℂ (Pi.single (gen v) 1)) := by
    intro v' hv'
    rw [sum_congr rfl fun c hc ↦ hchain v' hv' c hc, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2
        (shortestChains_nonempty hX (hS v hv) (hS v' hv')).card_pos.ne'), one_smul]
  simp only [meanImage, map_smul, map_sum]
  rw [sum_congr rfl hinner, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul ((S.card : ℂ)⁻¹), inv_mul_cancel₀ hS0, one_smul, smul_smul, hsg, one_smul]
end Image

/-! ### The generator images of the chain homomorphism -/

section ChainImg

variable {C V G s D : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype s]
  [Fintype G] [LinearOrder G] [DecidableEq G] (Gc : SimpleGraph C) [DecidableRel Gc.Adj]
  (cube : V → C) (ctr : C → V → V) (ψ ψb : V × s → G) (χ χb : V × V × s → G)
  (u : D → V → V → ℂ) (dα : V → V → ℝ) (σ : Finset C → V → ℂ)

open Classical in
/-- **The generator images of `Θ_{X,B}`** ([RN1, eq:rg-chain-homomorphism]): the mean of the
chain images for `ψ(v, β)` (transports `u_B`, legs `χ`) and `ψ̄(v, β)` (transports `u_B⁻¹`,
legs `χ̄`) with `v` over `X`; the identity on the other generators. -/
def chainImg (X : Finset C) (ζ : D) (g : G) : G → ℂ :=
  if h : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψ a = g then
    meanImage Gc cube ctr X (sitesOver cube X) (σ X) (u ζ) dα
      (fun a b ↦ χ (a, b, h.choose.2)) (fun v' ↦ ψ (v', h.choose.2)) h.choose.1
  else if h' : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψb a = g then
    meanImage Gc cube ctr X (sitesOver cube X) (σ X) (fun a b ↦ (u ζ a b)⁻¹) dα
      (fun a b ↦ χb (a, b, h'.choose.2)) (fun v' ↦ ψb (v', h'.choose.2)) h'.choose.1
  else Pi.single g 1

variable {Gc cube ctr ψ ψb χ χb u dα σ}

omit [Fintype G] [LinearOrder G] in
theorem chainImg_ψ (hψ : Function.Injective ψ) {X : Finset C} (ζ : D) {v : V}
    (hv : v ∈ sitesOver cube X) (β : s) :
    chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (ψ (v, β)) =
      meanImage Gc cube ctr X (sitesOver cube X) (σ X) (u ζ) dα (fun a b ↦ χ (a, b, β))
        (fun v' ↦ ψ (v', β)) v := by
  have h : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψ a = ψ (v, β) := ⟨(v, β), hv, rfl⟩
  rw [chainImg, dif_pos h, hψ h.choose_spec.2]

omit [Fintype G] [LinearOrder G] in
theorem chainImg_ψb (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {X : Finset C} (ζ : D) {v : V} (hv : v ∈ sitesOver cube X)
    (β : s) :
    chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (ψb (v, β)) =
      meanImage Gc cube ctr X (sitesOver cube X) (σ X) (fun a b ↦ (u ζ a b)⁻¹) dα
        (fun a b ↦ χb (a, b, β)) (fun v' ↦ ψb (v', β)) v := by
  have h0 : ¬ ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψ a = ψb (v, β) :=
    fun ⟨a, _, ha⟩ ↦ hdisj _ _ ha.symm
  have h : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψb a = ψb (v, β) := ⟨(v, β), hv, rfl⟩
  rw [chainImg, dif_neg h0, dif_pos h, hψb h.choose_spec.2]

omit [Fintype G] [LinearOrder G] in
theorem chainImg_of_forall {X : Finset C} (ζ : D) {g : G}
    (h : ∀ a : V × s, a.1 ∈ sitesOver cube X → ψ a ≠ g ∧ ψb a ≠ g) :
    chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g = Pi.single g 1 := by
  rw [chainImg, dif_neg fun ⟨a, ha, he⟩ ↦ (h a ha).1 he,
    dif_neg fun ⟨a, ha, he⟩ ↦ (h a ha).2 he]

omit [Fintype C] [Fintype G] [LinearOrder G] in
/-- **Every generator is an ordinary leg over `X`, a barred one, or neither.** -/
theorem chainImg_cases (X : Finset C) (g : G) :
    (∃ v ∈ sitesOver cube X, ∃ β, g = ψ (v, β)) ∨ (∃ v ∈ sitesOver cube X, ∃ β, g = ψb (v, β)) ∨
      ∀ a : V × s, a.1 ∈ sitesOver cube X → ψ a ≠ g ∧ ψb a ≠ g := by
  by_cases h1 : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψ a = g
  · obtain ⟨⟨v, β⟩, hv, rfl⟩ := h1
    exact Or.inl ⟨v, hv, β, rfl⟩
  by_cases h2 : ∃ a : V × s, a.1 ∈ sitesOver cube X ∧ ψb a = g
  · obtain ⟨⟨v, β⟩, hv, rfl⟩ := h2
    exact Or.inr (Or.inl ⟨v, hv, β, rfl⟩)
  · push Not at h1 h2
    exact Or.inr (Or.inr fun a ha ↦ ⟨h1 a ha, h2 a ha⟩)

omit [Fintype C] [DecidableEq V] [Fintype G] [LinearOrder G] [DecidableEq G] [Fintype s] in
theorem cube_mem_of_mem_sitesOver {X : Finset C} {v : V} (hv : v ∈ sitesOver cube X) :
    cube v ∈ X :=
  (mem_filter.1 hv).2

/-- **`himg`** ([RN1, §3.2]: at zero connection all `U_i^±` are one): at a connection with unit
transports, the projected image of `ψ(v, β)` is `σ_v ψ_av(β)`,
`ψ_av(β) = Vol⁻¹ ∑_{v'} σ_{v'} ψ(v', β)`. -/
theorem ordinaryProj_chainImg_ψ (hψ : Function.Injective ψ) (τ : G → Bool)
    (hτψ : ∀ a, τ (ψ a) = false) (hτχ : ∀ a, τ (χ a) = true) {X : Finset C}
    (hX : (Gc.induce (X : Set C)).Connected) {ζ₀ : D} (hu : ∀ a b, u ζ₀ a b = 1) {v : V}
    (hv : v ∈ sitesOver cube X) (β : s) :
    ordinaryProj τ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ₀ (ψ (v, β))) =
      σ X v • (((sitesOver cube X).card : ℂ)⁻¹ •
        ∑ v' ∈ sitesOver cube X, σ X v' • Pi.single (ψ (v', β)) 1) := by
  have hπ : ∀ g, ordinaryProj τ (Pi.single g 1) = (if τ g then (0 : ℂ) else 1) • Pi.single g 1 :=
    fun g ↦ by simpa [ordinaryProj, Pi.basisFun_apply] using
      monomialSubst_basisFun (Equiv.refl G) (fun g ↦ if τ g then (0 : ℂ) else 1) g
  rw [chainImg_ψ hψ ζ₀ hv β, map_meanImage_of_transport_eq_one _ hX
    (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') (cube_mem_of_mem_sitesOver hv) _ hu dα
    (fun a b ↦ by rw [hπ, hτχ]; simp)]
  simp only [hπ, hτψ]
  simp

/-- **`himgb`**: as `ordinaryProj_chainImg_ψ` for `ψ̄(v, β)`, with the inverse transports. -/
theorem ordinaryProj_chainImg_ψb (hψ : Function.Injective ψ) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G → Bool) (hτψb : ∀ a, τ (ψb a) = false)
    (hτχb : ∀ a, τ (χb a) = true) {X : Finset C} (hX : (Gc.induce (X : Set C)).Connected)
    {ζ₀ : D} (hu : ∀ a b, u ζ₀ a b = 1) {v : V} (hv : v ∈ sitesOver cube X) (β : s) :
    ordinaryProj τ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ₀ (ψb (v, β))) =
      σ X v • (((sitesOver cube X).card : ℂ)⁻¹ •
        ∑ v' ∈ sitesOver cube X, σ X v' • Pi.single (ψb (v', β)) 1) := by
  have hπ : ∀ g, ordinaryProj τ (Pi.single g 1) = (if τ g then (0 : ℂ) else 1) • Pi.single g 1 :=
    fun g ↦ by simpa [ordinaryProj, Pi.basisFun_apply] using
      monomialSubst_basisFun (Equiv.refl G) (fun g ↦ if τ g then (0 : ℂ) else 1) g
  rw [chainImg_ψb hψb hdisj ζ₀ hv β, map_meanImage_of_transport_eq_one _ hX
    (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') (cube_mem_of_mem_sitesOver hv) _
    (fun a b ↦ by rw [hu, inv_one]) dα (fun a b ↦ by rw [hπ, hτχb]; simp)]
  simp only [hπ, hτψb]
  simp

/-- **`hloc`** ([RN1, §3.2]: all new legs lie over `X` or at its admissible chain pairs): if the
legs of `X` contain the ordinary legs over `X` and the Hölder legs of the distinct chain pairs of
`X`, every image of a leg of `X` only involves legs of `X`. -/
theorem mem_legs_of_chainImg_apply_ne_zero (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {legs : Finset C → Set G}
    {X : Finset C} (hψl : ∀ a : V × s, a.1 ∈ sitesOver cube X → ψ a ∈ legs X ∧ ψb a ∈ legs X)
    (hχl : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → ∀ β,
      χ (a, b, β) ∈ legs X ∧ χb (a, b, β) ∈ legs X)
    (ζ : D) {g : G} (hg : g ∈ legs X) {g' : G}
    (h : chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g g' ≠ 0) : g' ∈ legs X := by
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · rw [chainImg_ψ hψ ζ hv β] at h
    obtain ⟨v', hv', rfl | ⟨f, hf, i, hi, hne, rfl⟩⟩ := exists_of_meanImage_apply_ne_zero h
    · exact (hψl _ hv').1
    · exact (hχl _ _ hne (isChainPair_chainPoint hf hi) β).1
  · rw [chainImg_ψb hψb hdisj ζ hv β] at h
    obtain ⟨v', hv', rfl | ⟨f, hf, i, hi, hne, rfl⟩⟩ := exists_of_meanImage_apply_ne_zero h
    · exact (hψl _ hv').2
    · exact (hχl _ _ hne (isChainPair_chainPoint hf hi) β).2
  · rw [chainImg_of_forall ζ hg', Pi.single_apply] at h
    split_ifs at h with hgg
    · exact hgg ▸ hg
    · exact absurd rfl h

/-- **`han`**: the image coefficients are differentiable in the connection when the transports of
distinct points are, and do not vanish there. -/
theorem differentiableOn_chainImg_apply [NormedAddCommGroup D] [NormedSpace ℂ D]
    (hψ : Function.Injective ψ) (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b)
    {U : Set D} (hud : ∀ a b, a ≠ b → DifferentiableOn ℂ (fun ζ ↦ u ζ a b) U)
    (hu0 : ∀ ζ ∈ U, ∀ a b, a ≠ b → u ζ a b ≠ 0) (X : Finset C) (g g' : G) :
    DifferentiableOn ℂ (fun ζ ↦ chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g g') U := by
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · exact (differentiableOn_meanImage_apply hud X _ _ dα _ _ v g').congr fun ζ _ ↦ by
      rw [chainImg_ψ hψ ζ hv β]
  · exact (differentiableOn_meanImage_apply (tr := fun ζ a b ↦ (u ζ a b)⁻¹)
      (fun a b hab ↦ (hud a b hab).inv fun ζ hζ ↦ hu0 ζ hζ a b hab) X _ _ dα _ _ v g').congr
      fun ζ _ ↦ by rw [chainImg_ψb hψb hdisj ζ hv β]
  · exact (differentiableOn_const ((Pi.single g (1 : ℂ) : G → ℂ) g')).congr fun ζ _ ↦ by
      rw [chainImg_of_forall ζ hg']

/-- **`hnorm`** ([RN1, eq:rg-adjustment-norm]): if the ordinary legs have weight `h`, the Hölder
legs weight `h₂ ≥ 0`, the signs are unimodular, and on the distinct chain pairs of `X`
`|u^{±1}| ≤ e^{t₀}` and `|d^α| ≤ d` at the connection `ζ`, then for shortest chains with
`n + 3 ≤ L_c`, `L_c t₀ ≤ 1` and `L_c d h₂ ≤ h/30` every generator is inflated by at most
`e (1 + 1/30)`. -/
theorem weightedCoeffNorm_ι_chainImg_le (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {w : G → ℝ} (hw : 0 ≤ w)
    {h h₂ : ℝ} (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) (hχw : ∀ a, w (χ a) = h₂)
    (hχbw : ∀ a, w (χb a) = h₂) (hh₂ : 0 ≤ h₂) {X : Finset C} (hσ : ∀ a, ‖σ X a‖ = 1)
    {ζ : D} {t₀ d Lc : ℝ} (ht₀ : 0 ≤ t₀) (hd : 0 ≤ d)
    (hu : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ‖u ζ a b‖ ≤ Real.exp t₀ ∧ ‖(u ζ a b)⁻¹‖ ≤ Real.exp t₀)
    (hdα : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → |dα a b| ≤ d)
    (hlen : ∀ a ∈ X, ∀ b ∈ X, (chainLength Gc X a b : ℝ) + 3 ≤ Lc) (hT : Lc * t₀ ≤ 1)
    (hD : Lc * d * h₂ ≤ h / 30) (g : G) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g)) ≤
      Real.exp 1 * (1 + 1 / 30) * w g := by
  have hsingle : ∀ g', weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (Pi.single g' 1)) = w g' :=
    fun g' ↦ by rw [← Pi.basisFun_apply ℂ, weightedCoeffNorm_ι_basis]
  have he := Real.exp_pos 1
  have hh0 : ∀ a : V × s, 0 ≤ h := fun a ↦ hψw a ▸ hw (ψ a)
  -- the bound of one chain image
  have hchain : ∀ (tr : V → V → ℂ) (leg : V → V → G) (gen : V → G),
      (∀ a b, w (leg a b) = h₂) → (∀ a, w (gen a) = h) →
      (∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → ‖tr a b‖ ≤ Real.exp t₀) →
      ∀ v ∈ sitesOver cube X, ∀ v' ∈ sitesOver cube X,
      ∀ f ∈ shortestChains Gc X (cube v) (cube v'),
      weightedCoeffNorm (Pi.basisFun ℂ G) w
        (ι ℂ (chainOf (σ X) tr dα leg (gen v') ctr f v v').image) ≤
        Real.exp 1 * (1 + 1 / 30) * h := by
    intro tr leg gen hlw hgw htr v hv v' hv' f hf
    have hn : (chainLength Gc X (cube v) (cube v') : ℝ) + 3 ≤ Lc :=
      hlen _ (cube_mem_of_mem_sitesOver hv) _ (cube_mem_of_mem_sitesOver hv')
    have hstep : ∀ i < chainLength Gc X (cube v) (cube v') + 2,
        ‖(chainOf (σ X) tr dα leg (gen v') ctr f v v').transport i‖ ≤ Real.exp t₀ := by
      intro i hi
      simp only [chainOf]
      split_ifs with he'
      · rw [norm_one]
        exact Real.one_le_exp ht₀
      · exact htr _ _ he' (isChainPair_chainPoint hf hi)
    have hsum : ∑ _i ∈ range (chainLength Gc X (cube v) (cube v') + 2), t₀ ≤ 1 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      nlinarith
    have hDsum : ∑ i ∈ range (chainOf (σ X) tr dα leg (gen v') ctr f v v').length,
        ‖(chainOf (σ X) tr dα leg (gen v') ctr f v v').weight i‖ ≤
          ((chainLength Gc X (cube v) (cube v') : ℝ) + 2) * d := by
      refine (sum_le_sum fun i hi ↦ (?_ : _ ≤ d)).trans (le_of_eq ?_)
      · simp only [chainOf]
        split_ifs with he'
        · rw [norm_zero]
          exact hd
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hdα _ _ he' (isChainPair_chainPoint hf (mem_range.1 hi))
      · rw [sum_const, card_range, nsmul_eq_mul]
        simp [chainOf]
    refine ((chainOf (σ X) tr dα leg (gen v') ctr f v v').weightedCoeffNorm_ι_image_le hw
      (w₁ := h) (w₂ := h₂)
      (fun i hi ↦ (chainOf (σ X) tr dα leg (gen v') ctr f v v').norm_partialTransport_le
        (t := fun _ ↦ t₀) (fun _ ↦ ht₀) hstep hsum hi)
      (by
        simp only [chainOf]
        rw [map_smul]
        refine (weightedCoeffNorm_smul_le hw _ _).trans (le_of_eq ?_)
        rw [hσ, one_mul, hsingle, hgw])
      (fun i _ ↦ by
        simp only [chainOf]
        rw [map_smul]
        refine (weightedCoeffNorm_smul_le hw _ _).trans (le_of_eq ?_)
        rw [hσ, one_mul, hsingle, hlw]) hh₂ hDsum).trans ?_
    have key : ((chainLength Gc X (cube v) (cube v') : ℝ) + 2) * d * h₂ ≤ h / 30 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd) hh₂).trans hD
    have := mul_le_mul_of_nonneg_left key he.le
    nlinarith
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · rw [chainImg_ψ hψ ζ hv β, hψw]
    exact weightedCoeffNorm_ι_meanImage_le hw hσ (by have := hh0 (v, β); positivity)
      fun v' hv' f hf ↦ hchain (u ζ) _ _ (fun a b ↦ hχw _) (fun a ↦ hψw _)
        (fun a b hab hp ↦ (hu a b hab hp).1) v hv v' hv' f hf
  · rw [chainImg_ψb hψb hdisj ζ hv β, hψbw]
    exact weightedCoeffNorm_ι_meanImage_le hw hσ (by have := hh0 (v, β); positivity)
      fun v' hv' f hf ↦
        hchain (fun a b ↦ (u ζ a b)⁻¹) _ _ (fun a b ↦ hχbw _) (fun a ↦ hψbw _)
          (fun a b hab hp ↦ (hu a b hab hp).2) v hv v' hv' f hf
  · rw [chainImg_of_forall ζ hg', hsingle]
    have : (1 : ℝ) ≤ Real.exp 1 * (1 + 1 / 30) := by
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right this (hw g)
    rwa [one_mul] at h2

omit [Fintype C] [Fintype V] [Fintype s] in
/-- **The phases of the mean** ([RN1, §3.2], the telescoping of the partial transports): under
the hypotheses of `monomialSubst_image_chainOf` on every shortest chain, substituting the
gauge-transformed mean gives `θ(v)` times the mean. -/
theorem monomialSubst_meanImage [Fintype C] {X : Finset C} {S : Finset V} {sg : V → ℂ}
    {tr tr' : V → V → ℂ} (dα : V → V → ℝ) (leg : V → V → G) (gen : V → G) (v : V)
    {θ : V → ℂ} (hθ : ∀ a, θ a ≠ 0) {lam : G → ℂ} (hgen : ∀ a, lam (gen a) = θ a)
    (hleg : ∀ a b, lam (leg a b) = θ a)
    (htr : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → tr' a b = θ a * (θ b)⁻¹ * tr a b) :
    monomialSubst (Equiv.refl G) lam (meanImage Gc cube ctr X S sg tr' dα leg gen v) =
      θ v • meanImage Gc cube ctr X S sg tr dα leg gen v := by
  simp only [meanImage, map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine sum_congr rfl fun v' _ ↦ sum_congr rfl fun f hf ↦ ?_
  rw [monomialSubst_image_chainOf sg dα leg gen f v v' hθ hgen hleg
    (fun i hi hne ↦ htr _ _ hne (isChainPair_chainPoint hf hi)), smul_smul]
  congr 1
  ring

/-- **`hgauge`** ([RN1, §3.2]: for a real gauge the factors along a partial chain telescope to the
phase difference at its endpoints): if the ordinary and Hölder legs have bar signs `±1` and the
photon sites `pos` of their (first) points, and the transport of a distinct chain pair of `X`
changes by `e^{i q (Λ(a) - Λ(b))}`, the images change like their generators. -/
theorem gaugeSubst_chainImg {T : Type*} (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (q : ℝ) {sgn : G → ℤˣ}
    {site : G → T} (pos : V → T) (hψs : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψbs : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1)
    (hχs : ∀ a b β, sgn (χ (a, b, β)) = 1 ∧ site (χ (a, b, β)) = pos a)
    (hχbs : ∀ a b β, sgn (χb (a, b, β)) = -1 ∧ site (χb (a, b, β)) = pos a)
    {X : Finset C} (Λ : T → ℝ) {ζ ζ₁ : D}
    (hu : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      u ζ₁ a b = Complex.exp (Complex.I * q * ((Λ (pos a) : ℂ) - Λ (pos b))) * u ζ a b)
    (g : G) :
    gaugeSubst q sgn site Λ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ₁ g) =
      gaugePhase q sgn site Λ g • chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g := by
  set θ : V → ℂ := fun a ↦ Complex.exp (Complex.I * q * Λ (pos a)) with hθ
  set θb : V → ℂ := fun a ↦ Complex.exp (-(Complex.I * q * Λ (pos a))) with hθb
  have hdiv : ∀ a b, Complex.exp (Complex.I * q * ((Λ (pos a) : ℂ) - Λ (pos b))) =
      θ a * (θ b)⁻¹ := fun a b ↦ by
    simp only [hθ, ← Complex.exp_neg, ← Complex.exp_add]
    ring_nf
  have hdivb : ∀ a b, (Complex.exp (Complex.I * q * ((Λ (pos a) : ℂ) - Λ (pos b))))⁻¹ =
      θb a * (θb b)⁻¹ := fun a b ↦ by
    simp only [hθb, ← Complex.exp_neg, ← Complex.exp_add]
    ring_nf
  have hp1 : ∀ g', sgn g' = 1 → ∀ a, site g' = pos a → gaugePhase q sgn site Λ g' = θ a :=
    fun g' h1 a h2 ↦ by simp [gaugePhase, hθ, h1, h2]
  have hpm1 : ∀ g', sgn g' = -1 → ∀ a, site g' = pos a → gaugePhase q sgn site Λ g' = θb a :=
    fun g' h1 a h2 ↦ by
      simp only [gaugePhase, hθb, h1, h2, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
      congr 1
      ring
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · rw [chainImg_ψ hψ ζ₁ hv β, chainImg_ψ hψ ζ hv β, hp1 _ (hψs _).1 v (hψs _).2]
    exact monomialSubst_meanImage (θ := θ) dα _ _ v (fun a ↦ Complex.exp_ne_zero _)
      (fun a ↦ hp1 _ (hψs _).1 a (hψs _).2) (fun a b ↦ hp1 _ (hχs a b β).1 a (hχs a b β).2)
      fun a b hab hp ↦ by rw [hu a b hab hp, hdiv]
  · rw [chainImg_ψb hψb hdisj ζ₁ hv β, chainImg_ψb hψb hdisj ζ hv β,
      hpm1 _ (hψbs _).1 v (hψbs _).2]
    exact monomialSubst_meanImage (θ := θb) dα _ _ v (fun a ↦ Complex.exp_ne_zero _)
      (fun a ↦ hpm1 _ (hψbs _).1 a (hψbs _).2)
      (fun a b ↦ hpm1 _ (hχbs a b β).1 a (hχbs a b β).2)
      fun a b hab hp ↦ by rw [hu a b hab hp, mul_inv, hdivb]
  · rw [chainImg_of_forall ζ₁ hg', chainImg_of_forall ζ hg']
    simpa [gaugeSubst, Pi.basisFun_apply] using monomialSubst_basisFun (Equiv.refl G) _ g

/-- **`ev ∘ Θ = ev` on the ordinary legs** ([RN1, §3.2]: "taking the two means reproduces the
original leg"): for an evaluation satisfying the torus Hölder relations of the transports `u_B`
on the distinct chain pairs of `X`, the image of `ψ(v, β)` evaluates to `ev ψ(v, β)`. -/
theorem map_ι_chainImg_ψ {A : Type*} [Ring A] [Algebra ℂ A]
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (hψ : Function.Injective ψ) {X : Finset C}
    (hX : (Gc.induce (X : Set C)).Connected) (hσ : ∀ a, σ X a * σ X a = 1) (ζ : D) {v : V}
    (hv : v ∈ sitesOver cube X) (β : s)
    (hH : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ev (ι ℂ (Pi.single (ψ (a, β)) 1)) =
        (u ζ a b * (σ X a * σ X b)) • ev (ι ℂ (Pi.single (ψ (b, β)) 1)) -
          (dα a b : ℂ) • ev (ι ℂ (Pi.single (χ (a, b, β)) 1))) :
    ev (ι ℂ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (ψ (v, β)))) =
      ev (ι ℂ (Pi.single (ψ (v, β)) 1)) := by
  rw [chainImg_ψ hψ ζ hv β]
  exact map_ι_meanImage ev hX (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') hv hσ hH

/-- **`ev ∘ Θ = ev` on the barred legs**: the Hölder relations of `ψ̄` use `u_B⁻¹`. -/
theorem map_ι_chainImg_ψb {A : Type*} [Ring A] [Algebra ℂ A]
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {X : Finset C} (hX : (Gc.induce (X : Set C)).Connected)
    (hσ : ∀ a, σ X a * σ X a = 1) (ζ : D) {v : V} (hv : v ∈ sitesOver cube X) (β : s)
    (hH : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ev (ι ℂ (Pi.single (ψb (a, β)) 1)) =
        ((u ζ a b)⁻¹ * (σ X a * σ X b)) • ev (ι ℂ (Pi.single (ψb (b, β)) 1)) -
          (dα a b : ℂ) • ev (ι ℂ (Pi.single (χb (a, b, β)) 1))) :
    ev (ι ℂ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (ψb (v, β)))) =
      ev (ι ℂ (Pi.single (ψb (v, β)) 1)) := by
  rw [chainImg_ψb hψb hdisj ζ hv β]
  exact map_ι_meanImage ev hX (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') hv hσ hH

/-- **`ev ∘ Θ = ev` on every generator** (the premise of `map_adjustFamily`): with the Hölder
relations of `ψ` and `ψ̄` on the distinct chain pairs of `X`, `ev (ι (img g)) = ev (gen g)` for
every generator `g`. -/
theorem map_ι_chainImg {A : Type*} [Ring A] [Algebra ℂ A]
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {X : Finset C}
    (hX : (Gc.induce (X : Set C)).Connected) (hσ : ∀ a, σ X a * σ X a = 1) (ζ : D)
    (hH : ∀ β, ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ev (ι ℂ (Pi.single (ψ (a, β)) 1)) =
        (u ζ a b * (σ X a * σ X b)) • ev (ι ℂ (Pi.single (ψ (b, β)) 1)) -
          (dα a b : ℂ) • ev (ι ℂ (Pi.single (χ (a, b, β)) 1)))
    (hHb : ∀ β, ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b →
      ev (ι ℂ (Pi.single (ψb (a, β)) 1)) =
        ((u ζ a b)⁻¹ * (σ X a * σ X b)) • ev (ι ℂ (Pi.single (ψb (b, β)) 1)) -
          (dα a b : ℂ) • ev (ι ℂ (Pi.single (χb (a, b, β)) 1))) (g : G) :
    ev (ι ℂ (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g)) = ev (ι ℂ (Pi.single g 1)) := by
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · exact map_ι_chainImg_ψ ev hψ hX hσ ζ hv β (hH β)
  · exact map_ι_chainImg_ψb ev hψb hdisj hX hσ ζ hv β (hHb β)
  · rw [chainImg_of_forall ζ hg']

/-- **A witness of the gauge hypothesis of `gaugeSubst_chainImg`**: a transport
`u = e^{i q (P(a) - P(b))}` of a potential `P` (the six-path phase of a pure gauge) changes by
`e^{i q (Λ(a) - Λ(b))}` when `Λ` is added to the potential. -/
theorem exp_potential_add (q : ℝ) {T : Type*} (P Λ : T → ℝ) (a b : T) :
    Complex.exp (Complex.I * q * (((P + Λ) a : ℂ) - (P + Λ) b)) =
      Complex.exp (Complex.I * q * ((Λ a : ℂ) - Λ b)) *
        Complex.exp (Complex.I * q * ((P a : ℂ) - P b)) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring

end ChainImg

end AbelianGauge.Extraction
