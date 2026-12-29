/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Model.ChamberDirac.LevelZeroRowBound
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain
public import GibbsMeasure.Model.ChamberDirac.DeterminantBound
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain

/-!
# The level-zero data of a connection near local pure gauges

FBM1 Proposition 6.1 at `k = 0` (QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280;
`F₀ = D_A + μ + b_L J P_L J*`, eq:level-zero-covariance l.7730) is stated at the link field
`z = e^{i q A}` (`expLinkC`) and at the phases `U_A(z', z) = e^{i q τ A(z', z)}` of `P_L(A)`
(l.7642–7655), `τ A(z', z)` the six-path average from the centre `z'` of the `L`-block of `z`:
FBM1's averaging phases at depth one, `expPhaseC q (nestedPhaseMap p L 1 lift) A`.

* `norm_sub_le_of_expLinkC_levelZeroData`: for a connection `A` within `θ₁` of a real `A₀` that
  is within `θ₀` of local pure gauges `dν_k` on the `L^j`-blocks meeting the enlarged cubes, the
  link field `e^{i q A}` and FBM1's phases at depth `j` satisfy the hypotheses of
  `exists_levelZero_localDeterminantZero` with `g_k = e^{i q ν_k}`,
  `δ = |q| (n + 1) L^j (θ₀ + 2 θ₁)` and `c = e`: link field and inverse within `δ` of the pure
  gauge, block ratios within `2 δ` of those of `g_k`, external bond phases and all phase ratios
  of modulus at most `e` (FBM1 eq:coarse-phase-bounds, `|φ_A^{±1}| ≤ e^{3 𝔦(A)/2}` with
  `e^{3 𝔦(A)} ≤ e`) when `2 |q| (n + 1) L^j θ₁ ≤ 1`.
* `exists_levelZero_localDeterminantZero_of_gauge`: **reduction of FBM1 Proposition 6.1 at
  `k = 0`, at FBM1's objects, to the local gauges** — near such an `A₀`, the identity
  `exp (∑_Z Ẽ₀(Z, A)) = det F₀(A)` and the activity bound hold for `‖A - A₀‖ ≤ θ₁`, and every
  `Ẽ₀(Z, ·)` is analytic on `‖A - A₀‖ < θ₁` (Osgood's lemma).
* `exists_levelZero_localDeterminantZero_of_isLocallyGaugeBounded`: **the same on FBM1's domain
  `G̃₀`** (`IsLocallyGaugeBounded (L^0) (L N') M (5 M) t`, the carrier's `G̃_k` at `k₀ = 0`) under
  `4 |q| (n + 1) L t ≤ 1` and `C_V |q| (n + 1) L (5 t) G₀ ≤ 1/2`, with analyticity at every such
  `A`.
* `exists_chargeCeiling_levelZero_localDeterminantZero`: **reduction of FBM1 Proposition 6.1
  at `k = 0` on `G̃₀` at FBM1's parameters** (NOT the source statement) — a charge ceiling
  `ē₀ > 0` such that for `0 < e ≤ ē₀`, `q = e`, `t = e^{-1+ε}` and
  `2^(n+3) r^{K_c} C_C G₀ ≤ sc` the identity, the activity bound and the analyticity hold on
  `G̃₀`.
* `norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded`: on `G̃₀`, `|q Im A| ≤ |q| t` and FBM1's
  level-zero phase ratios are at most `e` (eq:coarse-phase-bounds) when `2 |q| (n + 1) L t ≤ 1`.
* `exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed`: **reduction of FBM1
  Proposition 6.1 at `k = 0` to the bound in the printed-numeral form** (carrier `C_w`, periodic
  boundary; NOT the source statement) `C_d = 16 c_X C_w max{π/2 b e (1 + 2e), R_F + 1}` for
  `Ẽ₀(X, ·)` and `E^d₀(X, ·)` on `G̃₀`, in FBM1's dimension three at FBM1's weights.

## References

* FBM1: *Chamber fermion locality and local integration*, §1, §4.2 (eq:coarse-phase-bounds),
  §6 (Proposition 6.1).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge CubicalCell Complex

namespace AffineSignedPerm

section Gauge

variable {n N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {B : Type*} {β : (Fin (n + 1) → ZMod N) → B}

/-- **FBM1's level-zero data near local pure gauges** (the hypotheses of
`exists_levelZero_localDeterminantZero` at `z = e^{i q A}`, `φ_L = e^{i q τ_j A}`): if `A₀` is
real and within `θ₀` of `dν_k` on the links based in the blocks of `β` meeting the enlarged cube
of every corner `k`, `‖A - A₀‖ ≤ θ₁` on every link and `2 |q| (n + 1) L^j θ₁ ≤ 1`, then with
`g_k = e^{i q ν_k}` and `δ = |q| (n + 1) L^j (θ₀ + 2 θ₁)`:

* `e^{i q A}` and its inverse are within `δ` of the pure gauge of `g_k` on the enlarged cube;
* the block ratios `φ_L(v)⁻¹ φ_L(v')` there are within `2 δ` of `g_k(v)⁻¹ g_k(v')`;
* the external bond phases and all phase ratios have modulus at most `e` (FBM1
  eq:coarse-phase-bounds). -/
theorem norm_sub_le_of_expLinkC_levelZeroData {L : ℕ} (hL : Odd L) (j : ℕ)
    {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hβctr : ∀ x x', β x = β x' → blockIndex (L ^ j) (lift x) = blockIndex (L ^ j) (lift x'))
    (hβk : ∀ z x, blockIndex (L ^ j) z = blockIndex (L ^ j) (lift x) → β (p z) = β x)
    (sc : ℕ) (q : ℝ) (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
    (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) {θ₀ θ₁ : ℝ}
    (hA₀ : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ} (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁)
    (hqθ : 2 * |q| * ((n + 1) * L ^ j * θ₁) ≤ 1) :
    (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖expLinkC q A (linkEquiv (x, μ)) -
          gaugeLinkField p (fun y ↦ Circle.exp (q * ν k y)) (linkEquiv (x, μ))‖ ≤
        |q| * ((n + 1) * L ^ j * (θ₀ + 2 * θ₁)) ∧
      ‖(expLinkC q A (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField p (fun y ↦ Circle.exp (q * ν k y)) (linkEquiv (x, μ)) : Circle) :
            ℂ)⁻¹‖ ≤ |q| * ((n + 1) * L ^ j * (θ₀ + 2 * θ₁))) ∧
    (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((expPhaseC q (nestedPhaseMap p L j lift) A v)⁻¹ : ℂˣ) : ℂ) *
            expPhaseC q (nestedPhaseMap p L j lift) A v' -
          starRingEnd ℂ (Circle.exp (q * ν k v.1)) * Circle.exp (q * ν k v'.1)‖ ≤
        2 * (|q| * ((n + 1) * L ^ j * (θ₀ + 2 * θ₁)))) ∧
    (∀ x, ‖bondPhaseC p (expLinkC q A) x (Fin.last (n + 1))‖ ≤ Real.exp 1) ∧
    ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      ‖(((expPhaseC q (nestedPhaseMap p L j lift) A v)⁻¹ : ℂˣ) : ℂ) *
        expPhaseC q (nestedPhaseMap p L j lift) A v'‖ ≤ Real.exp 1 := by
  classical
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hq := abs_nonneg q
  set τ := nestedPhaseMap p L j lift with hτdef
  set Λ : ℝ := (n + 1) * L ^ j with hΛdef
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith [n.cast_nonneg (α := ℝ)])
    (one_le_pow₀ (by exact_mod_cast hL.pos))
  have hqθ' : |q| * θ₁ ≤ 1 / 2 := by
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) hq
    linarith
  set ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N :=
    fun x ↦ p (blockCenter (L ^ j) (blockIndex (L ^ j) (lift x))) with hctrdef
  have hctr : ∀ x x', β x = β x' → ctr x = ctr x' := fun x x' h ↦
    congrArg (fun z ↦ p (blockCenter (L ^ j) z)) (hβctr x x' h)
  have hτd : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ) := nestedPhaseMap_gradient p L j hlift
  have hτr : ∀ v, (τ (fun l ↦ (A₀ l : ℂ)) v).im = 0 := fun v ↦ by
    rw [hτdef, nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτb : ∀ (A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A' (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A' v‖ ≤ Λ * ε :=
    fun A' v ε hA' ↦
      norm_nestedPhaseMap_le_of_blockIndex p hL j lift A' v fun z μ hz ↦ hA' _ μ (hβk z v.1 hz)
  have hτD : ∀ v, ‖τ A v - τ (fun l ↦ (A₀ l : ℂ)) v‖ ≤ Λ * θ₁ := fun v ↦ by
    rw [← Pi.sub_apply, ← map_sub]
    exact hτb _ v θ₁ fun y μ _ ↦ hA _
  obtain ⟨hu₀, -, hφ₀⟩ := gaugeReference_spec p (β₁ := β) (fun _ _ h ↦ h) sc q τ ctr hctr hτd
    hτb A₀ ν hA₀
  have hθ₀ : ∀ k x, x ∈ cubeSites sc K (cubeNeighbours k) → 0 ≤ θ₀ := fun k x hx ↦
    (abs_nonneg _).trans (hA₀ k x 0 ⟨x, rfl, hx⟩)
  refine ⟨fun k x μ hx ↦ ?_, fun k v v' hvv hv hv' ↦ ?_, fun x ↦ ?_, fun v v' ↦ ?_⟩
  · have h0 := hθ₀ k x hx
    obtain ⟨h1, h1'⟩ := norm_expLinkC_sub_circleExp_le q (hA (linkEquiv (x, μ))) hqθ'
    have h2 := hu₀ k x μ hx
    have h2' : ‖((Circle.exp (q * A₀ (linkEquiv (x, μ))) : ℂ))⁻¹ -
        ((gaugeLinkField p (fun y ↦ Circle.exp (q * ν k y)) (linkEquiv (x, μ)) : Circle) :
          ℂ)⁻¹‖ ≤ |q| * θ₀ := by
      rw [← Circle.coe_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj,
        ← map_sub, RCLike.norm_conj]
      exact h2
    have hle : |q| * θ₀ + 2 * |q| * θ₁ ≤ |q| * (Λ * (θ₀ + 2 * θ₁)) := by
      have h3 : θ₀ + 2 * θ₁ ≤ Λ * (θ₀ + 2 * θ₁) := le_mul_of_one_le_left (by positivity) hΛ
      nlinarith
    exact ⟨((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans
      (by linarith), ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add h1' h2')).trans (by linarith)⟩
  · have h0 := hθ₀ k _ hv
    have h1 := norm_expPhaseC_ratio_sub_le q τ hτr hτD hqθ v v'
    have hu' : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖((Circle.exp (q * A₀ (linkEquiv (x, μ))) : Circle) : ℂ) -
          gaugeLinkField p (fun y ↦ Circle.exp (q * ν k y)) (linkEquiv (x, μ))‖ ≤
            |q| * (Λ * θ₀) := fun x μ hx ↦
      (hu₀ k x μ hx).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h0 hΛ) hq)
    have h2 := (norm_sub_le_of_coe_levelZeroData p β (cubeSites sc K (cubeNeighbours k))
      (fun l ↦ Circle.exp (q * A₀ l)) (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun y ↦ Circle.exp (q * ν k y)) hu' (hφ₀ k)).2.1 v v' hvv hv hv'
    refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans ?_
    nlinarith
  · have hIm : ∀ l, ‖q * (A l).im‖ ≤ |q| * θ₁ := fun l ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ hq
      have h := Complex.abs_im_le_norm (A l - A₀ l)
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
      exact h.trans (hA l)
    exact (norm_bondPhaseC_expLinkC_le p q A (mul_nonneg hq hθ₁) hIm x _).trans
      (Real.exp_le_exp.2 (by linarith))
  · have hb := norm_expPhaseC_le_and_norm_inv_le q τ hτr hτD
    rw [norm_mul]
    calc ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ * ‖(expPhaseC q τ A v' : ℂ)‖
        ≤ Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) :=
          mul_le_mul (hb v).2 (hb v').1 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp 1 := by
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith

end Gauge

/-! ### FBM1 Proposition 6.1 at `k = 0` near local pure gauges -/

section Determinant

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

open scoped Kronecker in
/-- **Reduction of FBM1 Proposition 6.1 at `k = 0`, at FBM1's objects, to the local gauges**
(QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280; `F₀ = D_A + μ + b_L J P_L J*`
l.7730, `P_L` with the phases `U_A(z', z) = e^{i q τ A(z', z)}` l.7642–7655): with the
constants of `exists_levelZero_localDeterminantZero` at `c = e` (uniform in `γ₅`), the link field
`z = e^{i q A}` (`expLinkC`) and FBM1's phases at depth one `φ_L = e^{i q τ₁ A}`
(`expPhaseC q (nestedPhaseMap p L 1 lift)`), for a real connection `A₀` within `θ₀` of local
pure gauges `dν_k` on the `L`-blocks meeting the enlarged cubes, under
`2 |q| (n + 1) L θ₁ ≤ 1` and `C_V |q| (n + 1) L (θ₀ + 2 θ₁) G₀ ≤ 1/2`:

* for every `A` with `‖A - A₀‖ ≤ θ₁` on every link, on four-component spinors with `det γ₅ = 1`,
  `exp (∑_Z Ẽ₀(Z, A)) = det F₀(A)`, and `|Ẽ₀(Z, A)| ≤ (R + g) T_Z log 2` for entry bounds `R`
  of `F₀(A)` and `g` of `γ₅` (`T_Z` as in `exists_levelZero_localDeterminantZero`), and both
  integrals defining `Ẽ₀(Z, A)` converge absolutely (l.8281–8282);
* every `Ẽ₀(Z, ·)` is analytic on the open set `‖A - A₀‖ < θ₁` (Osgood's lemma: bounded there,
  the entries of `F₀(A)` being at most `|M| + 2 · hoppingMass + b_L e`, and holomorphic on every
  complex line by the analyticity conjunct of `exists_levelZero_localDeterminantZero`).

The data hypotheses are discharged by `norm_sub_le_of_expLinkC_levelZeroData` at `j = 1`. On
FBM1's domain `G̃₀`: `exists_levelZero_localDeterminantZero_of_isLocallyGaugeBounded`. -/
theorem exists_levelZero_localDeterminantZero_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks L β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L ∣ sc → Odd (sc / L) → 3 * sc + L ≤ N →
      4 * L < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (q : ℝ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ), (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex L (lift x) = blockIndex L (lift x')) →
      (∀ z x, blockIndex L z = blockIndex L (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * ((n + 1) * L * θ₁) ≤ 1 →
      CV * (|q| * ((n + 1) * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      (∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ, (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
        (Fintype.card s = 4 → Γ.det = 1 →
          Complex.exp (∑ Z : Finset κ', localDeterminantZero
            (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
                (expPhaseC q (nestedPhaseMap p L 1 lift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z)) =
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
            (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
                (expPhaseC q (nestedPhaseMap p L 1 lift) A)).det) ∧
        (∀ R g' : ℝ, 0 ≤ R → 0 ≤ g' →
        (∀ i j, ‖(chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A)) i j‖ ≤ R) →
        (∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤ g') →
        ∀ Z : Finset κ', ‖localDeterminantZero
            (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
                (expPhaseC q (nestedPhaseMap p L 1 lift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z)‖ ≤
          (R + g') * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
            (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2) ∧
        (∀ Z : Finset κ', MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
                (expPhaseC q (nestedPhaseMap p L 1 lift) A)) *
            (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z) y).trace) (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
            (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z) y).trace)
            MeasureTheory.volume 0 1) ∧
        ∀ (Z : Finset κ') (y : ℝ), (Matrix.weightedRowNorm (Matrix.expWeight α
            (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              LatticeGauge.torusDist x.1.1 x'.1.1))
            (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z y) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∀ Z : Finset κ', AnalyticOnNhd ℂ (fun A ↦ localDeterminantZero
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (expPhaseC q (nestedPhaseMap p L 1 lift) A)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
            (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z))
        {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ | ∀ l, ‖A l - A₀ l‖ < θ₁} := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, H⟩ := exists_levelZero_localDeterminantZero γ w ρ hn
    hγ hγγ hρ hw0 L hbL (Real.exp_pos 1).le
  refine ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _
    hNK hdvd
    hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM q lift hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ hqθ hsmall ↦ ?_⟩
  have H' := H Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM
  have hβctr' : ∀ x x', β x = β x' →
      blockIndex (L ^ 1) (lift x) = blockIndex (L ^ 1) (lift x') := by
    simpa only [pow_one] using hβctr
  have hβk' : ∀ z x, blockIndex (L ^ 1) z = blockIndex (L ^ 1) (lift x) → β (p z) = β x := by
    simpa only [pow_one] using hβk
  have hqθ' : 2 * |q| * ((n + 1) * (L : ℝ) ^ 1 * θ₁) ≤ 1 := by rwa [pow_one]
  have hsmall' : CV * (|q| * ((n + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 := by
    rwa [pow_one]
  have hD := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
    norm_sub_le_of_expLinkC_levelZeroData p hL 1 hlift hβctr' hβk' sc q A₀ ν hA₀ hA hqθ'
  have hθ₁' : ∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ θ₁ := fun A hA ↦ (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hδ : ∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ |q| * ((n + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁)) :=
    fun A hA ↦ by have := hθ₁' A hA; positivity
  refine ⟨fun A hA ↦ H'.1 (expLinkC q A) (expPhaseC q (nestedPhaseMap p L 1 lift) A)
      (fun k y ↦ Circle.exp (q * ν k y)) _ (hδ A hA) (hD A hA).1 (hD A hA).2.1 (hD A hA).2.2.1
      (fun v v' _ ↦ (hD A hA).2.2.2 v v') hsmall', fun Z ↦ ?_⟩
  set 𝒟 := {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ |
    ∀ l, ‖A l - A₀ l‖ < θ₁} with h𝒟def
  have h𝒟 : IsOpen 𝒟 := by
    simp only [h𝒟def, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦
      isOpen_lt ((continuous_apply l).sub continuous_const).norm continuous_const
  have hle : ∀ A ∈ 𝒟, ∀ l, ‖A l - A₀ l‖ ≤ θ₁ := fun A hA l ↦ (hA l).le
  have hqθ₁ : ∀ A ∈ 𝒟, |q| * θ₁ ≤ 1 / 2 := fun A hA ↦ by
    have h0 := hθ₁' A (hle A hA)
    have h1 : (1 : ℝ) ≤ (n + 1) * L := one_le_mul_of_one_le_of_one_le
      (by linarith [n.cast_nonneg (α := ℝ)]) (by exact_mod_cast hL.pos)
    have : |q| * θ₁ ≤ |q| * ((n + 1) * L * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h0 h1) (abs_nonneg q)
    linarith
  have hHM : 0 ≤ AbelianGauge.hoppingMass γ w ρ := by
    unfold AbelianGauge.hoppingMass
    positivity
  have hS : ∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤
        ∑ i, ∑ j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ ‖((1 : Matrix ((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
        i j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1))) ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          Γ) i j‖) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hbound : ∀ A ∈ 𝒟, ‖localDeterminantZero
      (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
        (bL : ℂ) • blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L 1 lift) A)) (1 ⊗ₖ Γ)
      (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
        (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' Z)‖ ≤
      (|m + ρ / 2 * ∑ i, w i| + 2 * AbelianGauge.hoppingMass γ w ρ + bL * Real.exp 1 +
        ∑ i, ∑ j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖) *
        (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2 := fun A hA ↦ by
    have hz : ∀ b, ‖expLinkC q A b‖ ≤ 2 ∧ ‖(expLinkC q A b)⁻¹‖ ≤ 2 := fun b ↦ by
      obtain ⟨h1, h2⟩ := norm_expLinkC_sub_circleExp_le q (hle A hA b) (hqθ₁ A hA)
      have hq1 := hqθ₁ A hA
      constructor
      · refine (norm_le_norm_add_norm_sub' _ ((Circle.exp (q * A₀ b) : Circle) : ℂ)).trans ?_
        rw [Circle.norm_coe]
        linarith
      · refine (norm_le_norm_add_norm_sub' _ (((Circle.exp (q * A₀ b) : Circle) : ℂ))⁻¹).trans ?_
        rw [norm_inv, Circle.norm_coe, inv_one]
        linarith
    have hφ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((expPhaseC q (nestedPhaseMap p L 1 lift) A v)⁻¹ : ℂˣ) : ℂ)‖ *
          ‖(expPhaseC q (nestedPhaseMap p L 1 lift) A v' : ℂ)‖ ≤ Real.exp 1 := fun v v' _ ↦ by
      rw [← norm_mul]
      exact (hD A (hle A hA)).2.2.2 v v'
    have hF : ∀ i j, ‖(chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L 1 lift) A)) i j‖ ≤
        |m + ρ / 2 * ∑ i, w i| + 2 * AbelianGauge.hoppingMass γ w ρ + bL * Real.exp 1 :=
      fun i j ↦ by
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans (add_le_add
          (AbelianGauge.norm_chamberDiracC_apply_le p γ w ρ _ one_le_two hz i j) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbL]
        refine mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ j)).trans ?_) hbL.le
        exact sum_norm_blockMeanUnits_apply_le _ _ hφ i
    exact (H'.1 (expLinkC q A) (expPhaseC q (nestedPhaseMap p L 1 lift) A)
      (fun k y ↦ Circle.exp (q * ν k y)) _ (hδ A (hle A hA)) (hD A (hle A hA)).1
      (hD A (hle A hA)).2.1 (hD A (hle A hA)).2.2.1 (fun v v' _ ↦ (hD A (hle A hA)).2.2.2 v v')
      hsmall').2.1 _ _ (by positivity) (by positivity) hF hS Z
  refine analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul h𝒟
    (fun A hA ↦ ⟨_, Filter.eventually_of_mem (h𝒟.mem_nhds hA) (hbound)⟩) fun A hA v ↦ ?_
  have hU : IsOpen {t : ℂ | t • v + A ∈ 𝒟} :=
    h𝒟.preimage (by fun_prop : Continuous fun t : ℂ ↦ t • v + A)
  have hU0 : (0 : ℂ) ∈ {t : ℂ | t • v + A ∈ 𝒟} := by
    simp only [Set.mem_ofPred_eq, zero_smul, zero_add]
    exact hA
  have hc := H'.2 _ hU (fun t ↦ expLinkC q (t • v + A))
    (fun t ↦ expPhaseC q (nestedPhaseMap p L 1 lift) (t • v + A))
    (fun l ↦ (differentiable_expLinkC_affine q v A l).differentiableOn)
    (fun t _ l ↦ expLinkC_ne_zero q _ l)
    (fun v' ↦ (differentiable_coe_expPhaseC_affine q (nestedPhaseMap p L 1 lift) v A
      v').differentiableOn)
    (fun t ht ↦ ⟨fun k y ↦ Circle.exp (q * ν k y), _, hδ _ (hle _ ht), (hD _ (hle _ ht)).1,
      (hD _ (hle _ ht)).2.1, hsmall'⟩)
    (fun t ht ↦ (hD _ (hle _ ht)).2.2.1) (fun t ht v v' _ ↦ (hD _ (hle _ ht)).2.2.2 v v') Z
  simpa only [add_comm A] using (hc 0 hU0).differentiableAt (hU.mem_nhds hU0)

end Determinant

/-! ### FBM1 Proposition 6.1 at `k = 0` on `G̃₀` -/

section Domain

open ZMod EuclideanSpace LatticeGauge.Abelian
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 6.1 at `k = 0` on FBM1's domain `G̃₀` to smallness
conditions** (QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280; `G̃_k` l.7207–7218 at
`k = 0`): on the unit torus `(ℤ/L N')^{n+1}` (the carrier's `G̃_k` at `k₀ = 0`, one fine site per
unit block, written `L^0 L N'`) with FBM1's level-zero objects — the link field `e^{i q A}`, the
`L`-blocks `torusCoarse L N'`, the phases `e^{i q τ₁ A}` of `P_L` (`nestedPhaseMap` at depth one
with `torusLift`) — and the constants of `exists_levelZero_localDeterminantZero_of_gauge`, every
connection `A` of the total-connection domain `IsLocallyGaugeBounded (L^0) (L N') M (5 M) t`
(`M = sc` unit sites per cube, closed bound `t > 0`) with `4 |q| (n + 1) L t ≤ 1` and
`C_V |q| (n + 1) L (5 t) G₀ ≤ 1/2` satisfies `exp (∑_Z Ẽ₀(Z, A)) = det F₀(A)` (four-component
spinors, `det γ₅ = 1`), the activity bound and the absolute convergence of both integrals defining
`Ẽ₀(Z, A)` (l.8281–8282), and every `Ẽ₀(Z, ·)` is analytic at `A`. The real
part and the local potentials are those of `IsLocallyGaugeBounded.exists_abs_sub_gradient_le`
(`θ₀ = t`), the analyticity is on the ball of radius `θ₁ = 2 t` about the real part. At FBM1's
parameters (`q = e`, `t = e^{-1+ε}`) the two conditions involve `e^ε` only. -/
theorem exists_levelZero_localDeterminantZero_of_isLocallyGaugeBounded (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ),
      Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ q t : ℝ, 0 < t → 4 * |q| * ((n + 1) * L * t) ≤ 1 →
      CV * (|q| * ((n + 1) * L * (5 * t))) * G₀ ≤ 1 / 2 →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) t
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ((Fintype.card s = 4 → Γ.det = 1 →
          Complex.exp (∑ Z : Finset κ', localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)) =
          (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
            (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)).det) ∧
        (∀ R g' : ℝ, 0 ≤ R → 0 ≤ g' →
        (∀ i j, ‖(chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)) i j‖ ≤ R) →
        (∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤
            g') →
        ∀ Z : Finset κ', ‖localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)‖ ≤
          (R + g') * (#(blockedRowSupport (s := s) (N := L ^ 0 * (L * N')) sc X' Z) *
            (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2) ∧
        (∀ Z : Finset κ', MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)) *
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z) y).trace)
            (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z) y).trace)
            MeasureTheory.volume 0 1) ∧
        ∀ (Z : Finset κ') (y : ℝ), (Matrix.weightedRowNorm (Matrix.expWeight α
            (fun x x' : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
              LatticeGauge.torusDist x.1.1 x'.1.1))
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z y) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∀ Z : Finset κ', AnalyticAt ℂ (fun A ↦ localDeterminantZero
          (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
            (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)) A := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, H⟩ :=
    exists_levelZero_localDeterminantZero_of_gauge γ w ρ hn hγ hγγ hρ hw0 L hL hbL
  refine ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, fun N' _ Γ hΓ hΓΓ hanti m hm sc K _ hNK hdvd hodd hN3
    hsc κ' _ _ X' Kc hX' r hr hM q t ht hqt hsmall A hG ↦ ?_⟩
  have hβ : IsTorusBlocks L fun x : Fin (n + 1) → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hsc0 : sc / L ^ 0 = sc := by rw [pow_zero, Nat.div_one]
  have hG' : IsLocallyGaugeBounded (L ^ 0) (L * N') (sc / L ^ 0) ((5 * sc : ℕ) : ℝ) t
      (fun l ↦ A (LatticeLink.equivCubicalCell l)) := by
    rw [hsc0]
    exact hG
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG'.exists_abs_sub_gradient_le hNK
    (by rw [pow_zero]; exact one_dvd sc) (Nat.cast_le.2 (by rw [hsc0]; omega))
  have hℓ : (((L ^ 0 : ℕ) : ℝ)) = 1 := by simp
  rw [hℓ, div_one] at hA₀ hA
  have hb : ∀ x : Fin (n + 1) → ZMod (L ^ 0 * (L * N')), blockIndex L (torusLift x) =
      torusLift (torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x
    rwa [zero_add, pow_one] at h
  have hc : ∀ z : Fin (n + 1) → ℤ, torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
      (torusCast (L ^ 0 * (L * N')) z)) = torusCast N' (blockIndex L z) := fun z ↦ by
    have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := N') 0 z
    rwa [zero_add, pow_one] at h
  have H' := H Γ hΓ hΓΓ hanti (L ^ 0 * (L * N')) (torusCast _) (fun μ ↦ torusCast_single _ μ) _
    hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM q torusLift (torusCast_torusLift _)
    (fun x x' h ↦ by rw [hb, hb]; exact congrArg torusLift h)
    (fun z x h ↦ by rw [hc, h, hb, torusCast_torusLift]) A₀ ν t (2 * t) ht.le
    (fun k x μ hx ↦ by rw [torusCast_single]; exact hA₀ k x μ hx)
    ((le_of_eq (by ring)).trans hqt) ((le_of_eq (by ring)).trans hsmall)
  exact ⟨H'.1 A fun l ↦ (hA l).trans (by linarith),
    fun Z ↦ H'.2 Z A fun l ↦ (hA l).trans_lt (by linarith)⟩

/-- **Input of `exists_chargeCeiling_levelZero_det_div_eq_exp_sum_symmetrizedTerm` and
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 at `k = 0` on `G̃₀` at FBM1's parameters (the
identity
under `|s| = 4`, `det γ₅ = 1`, the bound and analyticity; NOT the source statement; QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8280; `G̃_k` l.7207–7218 at `k = 0` with the positive exponent
`ε`; the charge ceiling `\bar e_0` l.6251–6252, l.7256–7258): with the constants `G₀`, `C_C` of
`exists_levelZero_localDeterminantZero_of_isLocallyGaugeBounded` there is a charge ceiling
`ē₀ > 0` (all uniform in `γ₅`) such that for every charge `0 < e ≤ ē₀`, every cube side `sc` with
`2^(n+3) r^{K_c} C_C G₀ ≤ sc` and every connection `A` of `G̃₀` with bound `e^{-1+ε}`
(`IsLocallyGaugeBounded (L^0) (L N') sc (5 sc) (e^{-1+ε})`), at `q = e`:
`exp (∑_Z Ẽ₀(Z, A)) = det F₀(A)` (four-component spinors, `det γ₅ = 1`), the activity bound
`|Ẽ₀(Z, A)| ≤ (R + g) T_Z log 2`, the absolute convergence of both integrals defining `Ẽ₀(Z, A)`
(l.8281–8282), and every `Ẽ₀(Z, ·)` is analytic at `A`. The two smallness
conditions of the reduction involve `e · e^{-1+ε} = e^ε` only. -/
theorem exists_chargeCeiling_levelZero_localDeterminantZero (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CC, 0 ≤ CC ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ),
      Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ((Fintype.card s = 4 → Γ.det = 1 →
          Complex.exp (∑ Z : Finset κ', localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)) =
          (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
            (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)).det) ∧
        (∀ R g' : ℝ, 0 ≤ R → 0 ≤ g' →
        (∀ i j, ‖(chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) i j‖ ≤ R) →
        (∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤
            g') →
        ∀ Z : Finset κ', ‖localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)‖ ≤
          (R + g') * (#(blockedRowSupport (s := s) (N := L ^ 0 * (L * N')) sc X' Z) *
            (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2) ∧
        (∀ Z : Finset κ', MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) *
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z) y).trace)
            (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z) y).trace)
            MeasureTheory.volume 0 1) ∧
        ∀ (Z : Finset κ') (y : ℝ), (Matrix.weightedRowNorm (Matrix.expWeight α
            (fun x x' : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
              LatticeGauge.torusDist x.1.1 x'.1.1))
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z y) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∀ Z : Finset κ', AnalyticAt ℂ (fun A ↦ localDeterminantZero
          (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e A)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) X' Z)) A := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, H⟩ :=
    exists_levelZero_localDeterminantZero_of_isLocallyGaugeBounded γ w ρ hn hγ hγγ hρ hw0 L hL hbL
  have hX : 0 ≤ CV * ((n + 1) * L * 5) * G₀ := by positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 4 * ((n + 1) * L) + 2 * (CV * ((n + 1) * L * 5) * G₀) + 1 = D :=
    ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [← hD]; positivity
  refine ⟨G₀, hG₀, α, hα, CC, hCC, D⁻¹ ^ ε⁻¹, Real.rpow_pos_of_pos (inv_pos.2 hD0) _,
    fun N' _ Γ hΓ hΓΓ hanti m hm sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM e he he₀ A
      hG ↦ ?_⟩
  have hu : |e| * e ^ (-1 + ε) = e ^ ε := by
    rw [abs_of_pos he, ← Real.rpow_one_add' (y := -1 + ε) he.le (by simp [hε.ne']),
      add_neg_cancel_left]
  have huD : e ^ ε ≤ D⁻¹ :=
    (Real.rpow_le_rpow he.le he₀ hε.le).trans (Real.rpow_inv_rpow (inv_pos.2 hD0).le hε.ne').le
  refine H N' Γ hΓ hΓΓ hanti m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM e (e ^ (-1 + ε))
    (Real.rpow_pos_of_pos he _) ?_ ?_ A hG
  · calc 4 * |e| * ((n + 1) * L * e ^ (-1 + ε)) = 4 * ((n + 1) * L) * e ^ ε := by
          rw [← hu]; ring
      _ ≤ 4 * ((n + 1) * L) * D⁻¹ := by gcongr
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · calc CV * (|e| * ((n + 1) * L * (5 * e ^ (-1 + ε)))) * G₀ =
          CV * ((n + 1) * L * 5) * G₀ * e ^ ε := by rw [← hu]; ring
      _ ≤ CV * ((n + 1) * L * 5) * G₀ * D⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        have hnL : (0 : ℝ) ≤ (n + 1) * L := by positivity
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith

/-- **FBM1's level-zero phases on `G̃₀`** (QED3.tex 31a47c5 eq:coarse-phase-bounds at `k = 0`,
`|φ_A^{±1}| ≤ e^{3 𝔦(A)/2}` with `e^{3 𝔦(A)} ≤ e`): for a connection `A` of the total-connection
domain `IsLocallyGaugeBounded (L^0) (L N') M (5 M) t` on the unit torus, `|q Im A| ≤ |q| t` on
every link, and if `2 |q| (n + 1) L t ≤ 1` every ratio `|φ_A(v)⁻¹| |φ_A(v')|` of FBM1's phases
`e^{i q τ₁ A}` of `P_L(A)` is at most `e`: the hypotheses `hA`, `hφ` of
`norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`. The real part is that of
`IsLocallyGaugeBounded.exists_abs_sub_gradient_le`; the ratio bound is the last conjunct of
`norm_sub_le_of_expLinkC_levelZeroData` at `θ₀ = θ₁ = t`. -/
theorem norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded {L : ℕ} [NeZero L] (hL : Odd L)
    {N' sc K : ℕ} [NeZero N'] [NeZero K] (hNK : sc * K = L ^ 0 * (L * N')) (hsc : L ≤ 3 * sc)
    {q t : ℝ} {A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hG : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) t
      (fun l ↦ A (LatticeLink.equivCubicalCell l))) :
    (∀ l, ‖q * (A l).im‖ ≤ |q| * t) ∧
    (2 * |q| * ((n + 1) * L * t) ≤ 1 →
      ∀ v v' : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)),
        ‖(((expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A v)⁻¹ : ℂˣ) : ℂ)‖ *
          ‖(expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) A v' : ℂ)‖ ≤
            Real.exp 1) := by
  have hsc0 : sc / L ^ 0 = sc := by rw [pow_zero, Nat.div_one]
  have hG' : IsLocallyGaugeBounded (L ^ 0) (L * N') (sc / L ^ 0) ((5 * sc : ℕ) : ℝ) t
      (fun l ↦ A (LatticeLink.equivCubicalCell l)) := by
    rw [hsc0]
    exact hG
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG'.exists_abs_sub_gradient_le hNK
    (by rw [pow_zero]; exact one_dvd sc) (Nat.cast_le.2 (by rw [hsc0]; omega))
  have hℓ : (((L ^ 0 : ℕ) : ℝ)) = 1 := by simp
  rw [hℓ, div_one] at hA₀ hA
  refine ⟨fun l ↦ ?_, fun hqt v v' ↦ ?_⟩
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    have h := Complex.abs_im_le_norm (A l - A₀ l)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans (hA l)
  have hb : ∀ x : Fin (n + 1) → ZMod (L ^ 0 * (L * N')), blockIndex (L ^ 1) (torusLift x) =
      torusLift (torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x
    rwa [zero_add] at h
  have hc : ∀ z : Fin (n + 1) → ℤ, torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
      (torusCast (L ^ 0 * (L * N')) z)) = torusCast N' (blockIndex (L ^ 1) z) := fun z ↦ by
    have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := N') 0 z
    rwa [zero_add] at h
  have hqθ : 2 * |q| * ((n + 1) * (L : ℝ) ^ 1 * t) ≤ 1 := by rwa [pow_one]
  have h := (norm_sub_le_of_expLinkC_levelZeroData (torusCast (L ^ 0 * (L * N')))
    (β := fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) hL 1
    (torusCast_torusLift _) (fun x x' h ↦ by rw [hb, hb]; exact congrArg torusLift h)
    (fun z x h ↦ by rw [hc, h, hb, torusCast_torusLift]) sc q A₀ ν
    (fun k x μ hx ↦ by rw [torusCast_single]; exact hA₀ k x μ hx) hA hqθ).2.2.2 v v'
  rwa [norm_mul] at h

end Domain

/-! ### Reduction of FBM1 Proposition 6.1 at `k = 0` to the printed-numeral bound -/

section PrintedBound

open ZMod EuclideanSpace LatticeGauge.Abelian SimpleGraph
open scoped Kronecker

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (ρ : ℝ)

/-- **The size form of a row count over a walk weight**: with `r = e^{κ_w}`, `κ_w ≥ κ + 2`,
`κ ≥ 0`, at most `S` rows per cube of `Z` and a size `d ≤ #Z - 1`,
`#rows · P r^{-#Z} ≤ P S e^{-(κ+1) d}`. -/
theorem mul_div_exp_pow_le_of_card_rows_le {nZ rows : ℕ} {κ κw d P S : ℝ} (hκ : 0 ≤ κ)
    (hκw : κ + 2 ≤ κw) (hP : 0 ≤ P) (hS : 0 ≤ S) (hrows : (rows : ℝ) ≤ nZ * S)
    (hd : d ≤ nZ - 1) :
    rows * (P / Real.exp κw ^ nZ) ≤ P * S * Real.exp (-((κ + 1) * d)) := by
  have hpow : Real.exp κw ^ nZ = Real.exp (κw * nZ) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hnZ : (nZ : ℝ) ≤ Real.exp (-((κ + 1) * d)) * Real.exp (κw * nZ) := by
    rw [← Real.exp_add]
    have h1 : (nZ : ℝ) + 1 ≤ Real.exp nZ := Real.add_one_le_exp _
    have h2 : (κ + 1) * d ≤ (κ + 1) * nZ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : (κ + 2) * nZ ≤ κw * nZ := mul_le_mul_of_nonneg_right hκw (Nat.cast_nonneg _)
    have h3 : Real.exp nZ ≤ Real.exp (-((κ + 1) * d) + κw * nZ) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  rw [hpow, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
  calc (rows : ℝ) * P ≤ nZ * S * P := mul_le_mul_of_nonneg_right hrows hP
    _ ≤ Real.exp (-((κ + 1) * d)) * Real.exp (κw * nZ) * S * P := by gcongr
    _ = _ := by ring

/-- **FBM1's level-zero component bound from the weighted row norm** (the `k = 0` line
`|S_{0,y}(X, A)(x, x')|_c ≤ C_w (1 + y)⁻¹ e^{-γ_w d(c, c') - κ_w d_M(X)}` of QED3.tex 31a47c5
l.8250–8252, `|·|_c` the matrix norm induced by the component sup norm, l.8254–8255): if the
`exp (ϑ d)`-weighted row norm of `S` (`d` the `ℓ¹` distance of the sites `π x`) is at most
`c / (e^{κ_w})^{|X|}` for a wall-connected polymer `X`, then for `0 ≤ γ_w ≤ ϑ`, `κ_w ≥ 0`, every
row `x` and every injective family `f` of columns at one site `z'`:
`∑_j ‖S x (f j)‖ ≤ c e^{-γ_w d(π x, z') - κ_w d_M(X)}`, `d` the sup distance of the sites. At a
chamber point `x' = (c', g')` with `f j = (x', j)` the left side is the row of the spinor block
`S(x, x')`, whose maximum over the rows is `|S(x, x')|_c` (`Matrix.linfty_opNorm_def`). -/
theorem sum_norm_le_of_weightedRowNorm_le_size {m ι : Type*} [Fintype m] [Fintype ι] {R K : ℕ}
    (π : m → Fin 3 → ZMod R) {ϑ γw κw c : ℝ} (hγ0 : 0 ≤ γw) (hγϑ : γw ≤ ϑ) (hκ : 0 ≤ κw)
    (hc : 0 ≤ c) (S : Matrix m m ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hS : (Matrix.weightedRowNorm (Matrix.expWeight ϑ fun x x' ↦
      LatticeGauge.torusDist (π x) (π x')) S : ℝ) ≤ c / Real.exp κw ^ #X)
    (x : m) (f : ι → m) (hf : Function.Injective f) (z' : Fin 3 → ZMod R)
    (hfz : ∀ j, π (f j) = z') :
    ∑ j, ‖S x (f j)‖ ≤
      c * Real.exp (-(γw * ZMod.torusSupDist (π x) z') - κw * AbelianGauge.Polymer.size K X) := by
  set D : ℝ := ((ZMod.torusSupDist (π x) z' : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hw : ∀ j, ‖S x (f j)‖ ≤ Real.exp (-(γw * D)) *
      (Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j))) * ‖S x (f j)‖) := fun j ↦ by
    have h1 : D ≤ LatticeGauge.torusDist (π x) (π (f j)) := by
      rw [hD, ← hfz j]
      exact LatticeGauge.torusSupDist_le_torusDist _ _
    have h2 : γw * D ≤ ϑ * LatticeGauge.torusDist (π x) (π (f j)) :=
      (mul_le_mul_of_nonneg_left h1 hγ0).trans
        (mul_le_mul_of_nonneg_right hγϑ (hD0.trans h1))
    have h5 : 1 ≤ Real.exp (-(γw * D)) *
        Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖S x (f j)‖ = 1 * ‖S x (f j)‖ := (one_mul _).symm
      _ ≤ (Real.exp (-(γw * D)) * Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j)))) *
          ‖S x (f j)‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = _ := by ring
  have hrow := NNReal.coe_le_coe.2 (Matrix.sum_le_weightedRowNorm
    (w := Matrix.expWeight ϑ fun x x' ↦ LatticeGauge.torusDist (π x) (π x')) (A := S) x)
  push_cast at hrow
  have hmap : ∑ j, Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j))) * ‖S x (f j)‖ ≤
      ∑ x', Real.exp (ϑ * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖ := by
    refine (Finset.sum_map univ ⟨f, hf⟩
      (fun x' ↦ Real.exp (ϑ * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖)).symm.le.trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
  have hp := inv_exp_pow_card_le hX hκ
  have hE : 0 ≤ Real.exp (-(γw * D)) := (Real.exp_pos _).le
  have h1 : Real.exp (-κw) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 : 0 ≤ c * Real.exp (-(γw * D)) *
      Real.exp (-(κw * AbelianGauge.Polymer.size K X)) := by positivity
  calc ∑ j, ‖S x (f j)‖ ≤ ∑ j, Real.exp (-(γw * D)) *
        (Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j))) * ‖S x (f j)‖) :=
        sum_le_sum fun j _ ↦ hw j
    _ = Real.exp (-(γw * D)) *
        ∑ j, Real.exp (ϑ * LatticeGauge.torusDist (π x) (π (f j))) * ‖S x (f j)‖ := by
        rw [mul_sum]
    _ ≤ Real.exp (-(γw * D)) * (c * (Real.exp κw ^ #X)⁻¹) := by
        rw [← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((hmap.trans hrow).trans hS) hE
    _ ≤ Real.exp (-(γw * D)) * (c * (Real.exp (-κw) *
        Real.exp (-(κw * AbelianGauge.Polymer.size K X)))) := by gcongr
    _ = c * Real.exp (-(γw * D)) * Real.exp (-(κw * AbelianGauge.Polymer.size K X)) *
        Real.exp (-κw) := by ring
    _ ≤ c * Real.exp (-(γw * D)) * Real.exp (-(κw * AbelianGauge.Polymer.size K X)) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = c * Real.exp (-(γw * D) - κw * AbelianGauge.Polymer.size K X) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

/-- **Input of `exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le` and
`exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 at `k = 0` (carrier `C_w`, periodic boundary) — NOT
the source statement: the bound in the printed-numeral form (QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8275–8288; the `k = 0` row bound eq:first-step-Dirac-row-bound
l.8323–8335): in FBM1's dimension three with FBM1's weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`,
four-component spinors, `0 < b_L ≤ b` (FBM1's `b_L = b / L`) and the mass `μ = m + (ρ/2) ∑ wᵢ`,
`0 ≤ m ≤ 1`, there are a rate `γd > 0` and a constant `C` such that for every `κ ≥ 0` and
`κ_w ≥ κ + 2` there is a charge ceiling `ē₀ > 0`, with one threshold constant `M₀` fixed before
`κ`, all uniform in `γ₅`, with: for `M = sc ≥ M₀ e^{27 κ_w}` unit sites per cube (the parametrix
smallness `2^5 r^{K_c} C_C G₀ ≤ M` at `r = e^{κ_w}`, `K_c = 27`; FBM1's
`M ≥ 108 π C_V a' e^{27 κ'}`, l.20909–20910), `0 < e ≤ ē₀`, `A ∈ G̃₀` with bound `e^{-1+ε}` and
face-connected `X`, the level-zero term `Ẽ₀(X, ·)` and `E^d₀(X, ·) = symmetrizedTerm Ẽ₀(X, ·)`
at `q = e` are analytic at `A` and bounded by `C_d M³ e^{-(κ+1) d_M(X)}` with the printed
`C_d = 16 c_X C_w max{π/2 b e (1 + 2e), 2 + 58 e + b e}`, `c_X = 54`, `C_w = 2^6 e^{27 κ_w} C`
(FBM1 fixes `ρ = 1/2`; the form of
`exists_chargeCeiling_norm_localDeterminantC_le_printed` at `k₀ ≥ 1`); and the same `C_w`
witnesses FBM1's level-zero component bound (l.8250–8252): for `0 ≤ γ_w ≤ γd`, every `y`, every
row `v` and every chamber point `v' = (c', g')`, `∑_j |S_{0,y}(X, A)(v, (v', j))| ≤
C_w (1 + |y|)⁻¹ e^{-γ_w d(c, c') - κ_w d_M(X)}` (the rows of the spinor block, whose maximum is
`|·|_c`; `γd` the rate `α` of the carrier's level-zero weighted row norm,
`sum_norm_le_of_weightedRowNorm_le_size`). At `k = 0` the factor
`2 + 58 e + b e` is `R_F + 1`: the entries of `F₀(A)` are at most `R_F = 58 e + 1 + b e`
(`norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`, with FBM1's level-zero phase
ratios `≤ e` from `norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded`) and those of `1 ⊗ γ₅`
at most `1` (`γ₅` unitary). `C` is the constant `G₀` of
`exists_chargeCeiling_levelZero_localDeterminantZero` (the carrier's level-zero propagator bound,
Divergences DEF-W111-SCALE); the rows `≤ 192 M³ #X` (`card_blockedRowSupport_cubeNeighbours_le`,
`|G| = 48`), `log 2 ≤ 1` and `2^5 · 192 ≤ 16 · 54 · 2^6` give the printed form. Evenness and
reality of `E^d₀` are `symmetrizedTerm_neg` and `conj_symmetrizedTerm_star`. -/
theorem exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) {b bL : ℝ} (hbL : 0 < bL) (hbLb : bL ≤ b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * κw) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e A) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e A)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) (fun k ↦ cubeNeighbours k)
            X)‖ ≤
        16 * 54 * (2 ^ 6 * Real.exp (27 * κw) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) * (sc : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      ‖symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) A‖ ≤
        16 * 54 * (2 ^ 6 * Real.exp (27 * κw) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) * (sc : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      AnalyticAt ℂ (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) A ∧
      AnalyticAt ℂ (symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X))) A ∧
      ∀ γw : ℝ, 0 ≤ γw → γw ≤ γd → ∀ (y : ℝ)
        (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × s)
        (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
        ∑ j : s, ‖levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e A)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) (fun k ↦ cubeNeighbours k)
            X y v (v', j)‖ ≤
        2 ^ 6 * Real.exp (27 * κw) * C * (1 + |y|)⁻¹ *
          Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) - κw * AbelianGauge.Polymer.size K X) := by
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  obtain ⟨G₀, hG₀, α, hα, CC, hCC, ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_levelZero_localDeterminantZero
    (n := 2) γ ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) hγ hγγ hρ hw0 L hL hbL hε
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hD0 : (0 : ℝ) < 6 * L := by linarith
  refine ⟨α, hα, G₀, hG₀, 2 ^ (2 + 3) * CC * G₀, fun κ hκ κw hκw ↦
    ⟨min ē₀ ((6 * L : ℝ)⁻¹ ^ ε⁻¹), lt_min hē₀ (Real.rpow_pos_of_pos (inv_pos.2 hD0) _),
    fun N' _ Γ hΓ hΓΓ hanti m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hG X hX ↦ ?_⟩⟩
  have hu : |e| * e ^ (-1 + ε) = e ^ ε := by
    rw [abs_of_pos he, ← Real.rpow_one_add' (y := -1 + ε) he.le (by simp [hε.ne']),
      add_neg_cancel_left]
  have huD : e ^ ε ≤ (6 * L : ℝ)⁻¹ :=
    (Real.rpow_le_rpow he.le (he₀.trans (min_le_right _ _)) hε.le).trans
      (Real.rpow_inv_rpow (inv_pos.2 hD0).le hε.ne').le
  have hD1 : (6 * L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦ by
    simpa using card_cubeNeighbours_le k
  have hexp : Real.exp κw ^ 27 = Real.exp (27 * κw) := by
    rw [← Real.exp_nat_mul]
    norm_num
  replace hM : (2 : ℝ) ^ (2 + 3) * Real.exp κw ^ 27 * CC * G₀ ≤ sc := by
    rw [hexp]
    exact le_of_eq_of_le (by ring) hM
  have hb0 : 0 ≤ b := hbL.le.trans hbLb
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  have hU : Γ ∈ Matrix.unitaryGroup s ℂ :=
    Matrix.mem_unitaryGroup_iff.2 (by rw [Matrix.star_eq_conjTranspose, hΓ.eq, hΓΓ])
  have hg : ∀ i j, ‖((1 : Matrix ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
      ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ Γ) i j‖ ≤ 1 := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.kronecker_apply, norm_mul]
    refine (mul_le_mul ?_ (entry_norm_bound_of_unitary hU _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hR0 : 0 ≤ 58 * Real.exp 1 + 1 + b * Real.exp 1 + 1 :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg hb0 (Real.exp_pos 1).le)) zero_le_one
  have hmax : 58 * Real.exp 1 + 1 + b * Real.exp 1 + 1 ≤
      max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
        (2 + 58 * Real.exp 1 + b * Real.exp 1) := (le_of_eq (by ring)).trans (le_max_right _ _)
  have hm : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := hR0.trans hmax
  have hP : 0 ≤ 2 ^ (2 + 3) * Real.exp κw ^ 27 * G₀ := mul_nonneg (by positivity) hG₀
  have hrows : ((#(blockedRowSupport (s := s) (N := L ^ 0 * (L * N')) sc
      (fun k ↦ cubeNeighbours k) X) : ℕ) : ℝ) ≤ #X * ((sc : ℝ) ^ 3 * 192) := by
    have h := card_blockedRowSupport_cubeNeighbours_le (s := s) (n := 2) hNK X
    rw [card_signedPerm_eq, hs] at h
    refine (Nat.cast_le.2 h).trans_eq ?_
    push_cast [Nat.factorial_two]
    ring
  have h1 := mul_div_exp_pow_le_of_card_rows_le (P := 2 ^ (2 + 3) * Real.exp κw ^ 27 * G₀)
    hκ hκw hP (by positivity) hrows (AbelianGauge.Polymer.size_le_card_sub_one hX)
  have hQ : 0 ≤ Real.exp κw ^ 27 * G₀ * (sc : ℝ) ^ 3 *
      Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hG₀) (by positivity)) (Real.exp_pos _).le
  have hfin : ∀ x : ℝ, x ≤ (58 * Real.exp 1 + 1 + b * Real.exp 1 + 1) *
      (#(blockedRowSupport (s := s) (N := L ^ 0 * (L * N')) sc (fun k ↦ cubeNeighbours k) X) *
        (2 ^ (2 + 3) * Real.exp κw ^ 27 * G₀ / Real.exp κw ^ #X)) * Real.log 2 →
      x ≤
        16 * 54 * (2 ^ 6 * Real.exp (27 * κw) * G₀) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) * (sc : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := fun x hx ↦ by
    refine hx.trans ?_
    calc _ ≤ (58 * Real.exp 1 + 1 + b * Real.exp 1 + 1) *
          (2 ^ (2 + 3) * Real.exp κw ^ 27 * G₀ * ((sc : ℝ) ^ 3 * 192) *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X))) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hR0) hlog (Real.log_nonneg one_le_two)
            (mul_nonneg hR0 ((mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg hP (by positivity))).trans h1))
      _ = 6144 * (58 * Real.exp 1 + 1 + b * Real.exp 1 + 1) *
          (Real.exp κw ^ 27 * G₀ * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X))) := by ring
      _ ≤ 6144 * max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) *
          (Real.exp κw ^ 27 * G₀ * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num)) hQ
      _ ≤ 55296 * max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) *
          (Real.exp κw ^ 27 * G₀ * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hm) hQ
      _ = _ := by
          rw [hexp]
          ring
  have hqt : 2 * |e| * ((((2 : ℕ) : ℝ) + 1) * L * e ^ (-1 + ε)) ≤ 1 :=
    calc _ = 6 * L * (|e| * e ^ (-1 + ε)) := by push_cast; ring
      _ ≤ 6 * L * (6 * L : ℝ)⁻¹ := by rw [hu]; gcongr
      _ = 1 := mul_inv_cancel₀ hD0.ne'
  have hA1 : ∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) → ∀ l, ‖e * (B l).im‖ ≤ 1 := fun B hB l ↦
    ((norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded (n := 2) (q := e) hL hNK (by omega)
      hB).1 l).trans (by rw [hu]; linarith)
  have hφ : ∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) →
      ∀ v v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3),
        ‖(((expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B v)⁻¹ : ℂˣ) : ℂ)‖ *
          ‖(expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B v' : ℂ)‖ ≤
            Real.exp 1 := fun B hB ↦
    (norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded (n := 2) (q := e) hL hNK (by omega)
      hB).2 hqt
  have hR1 : 0 ≤ 58 * Real.exp 1 + 1 + b * Real.exp 1 :=
    add_nonneg (by positivity) (mul_nonneg hb0 (Real.exp_pos 1).le)
  have hK := fun (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
      (hB : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l))) ↦
    H N' Γ hΓ hΓΓ hanti m hm0 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K)
      (fun k ↦ cubeNeighbours k) 27 hX' (Real.exp κw) (Real.one_le_exp (by linarith only [hκ, hκw]))
      hM e he (he₀.trans (min_le_left _ _)) B hB
  have hFF := fun (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
      (hB : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l))) ↦
    norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le
      (torusCast (L ^ 0 * (L * N'))) hγ hγγ hs hρ.le hρ1 hm0 hm1 (hA1 B hB)
      (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x))
      _ (fun v v' _ ↦ hφ B hB v v') hbL.le hbLb
  have hall := fun (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
      (hB : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l))) ↦
    And.intro (hfin _ ((hK B hB).1.2.1 _ 1 hR1 zero_le_one (hFF B hB) hg X)) ((hK B hB).2 X)
  have h₁ := hall A hG
  have h₂ := hall (-A) hG.neg
  have h₃ := hall (star A) hG.star
  have h₄ := hall (-star A) hG.star.neg
  refine ⟨h₁.1, norm_fourTermMean_le h₁.1 h₂.1 h₃.1 h₄.1, h₁.2,
    analyticAt_symmetrizedTerm h₁.2 h₂.2 h₃.2 h₄.2, fun γw hγ0 hγ y v v' ↦ ?_⟩
  have hc : 0 ≤ 2 ^ (2 + 3) * Real.exp κw ^ 27 * G₀ * (1 + |y|)⁻¹ := by positivity
  have h := sum_norm_le_of_weightedRowNorm_le_size
    (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × s ↦ x.1.1) hγ0 hγ
    (by linarith only [hκ, hκw]) hc _ hX ((hK A hG).1.2.2.2 X y) v (fun j : s ↦ (v', j))
    (Prod.mk_right_injective v') v'.1 fun _ ↦ rfl
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [hexp]
  have h56 : (2 : ℝ) ^ (2 + 3) ≤ 2 ^ 6 := by norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h56 (Real.exp_pos _).le) hG₀) (by positivity)

end PrintedBound

end AffineSignedPerm
