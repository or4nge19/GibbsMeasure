/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows

/-!
# The imaginary part and the curvature of the total connection

[RN1, eq:rg-total-imaginary-curvature-bounds]: for `𝒜 ∈ R̃_k`, `𝒞 ∈ 𝔛_k` (`connectionDomain`,
at scale `n` with bounds `θ₁, θ₂` and `t₁, t₂`, read through their closed bounds), the total
connection `B = 𝒜 + 𝒞` has
`n |q Im B| ≤ |q| (θ₁ + t₁)` on every link (the real part `A₀` of `𝒜` has no imaginary part) and
`n² |q dB| ≤ |q| (4 θ₂ + 2 t₂)` on every plaquette (every plaquette lies in a ball of blocks where
`A₀` is a real gauge transform of a regular field, and gradients have no curl). At `q = e_k`,
`θ₁ = e_k^{-3/4+ε}`, `θ₂ = e_k^{-3/4+2ε}`, `t₁ = e_k^{-1+2ε}`, `t₂ = e_k^{-1+3ε}` these are
`𝔦 ≤ e_k^{1/4+ε} + e_k^{2ε}` and `q_d ≤ 4 e_k^{1/4+2ε} + 2 e_k^{3ε}`.

* `norm_mul_im_le_of_mem_connectionDomain`, `norm_mul_curl_le_of_mem_connectionDomain`: the two
  bounds on the lattice links and plaquettes.
* `norm_mul_im_cubical_le`, `norm_mul_coboundary_le`: the same for the cubical field `A` with
  `A (x → x + e_μ) = B ⟨x, μ⟩` (the dictionary `linkEquiv`, `coboundary_one_apply`), the
  hypotheses `hIm`, `hA` of the reconstruction row bounds.
* `sum_norm_reconstructionC_le_constant_of_mem_connectionDomain` ([RN1,
  eq:rg-reconstruction-coefficient-bound] on `R̃_k + 𝔛_k`): in three dimensions, under the charge
  conditions eq:rg-domain-charge-conditions, the coefficient row sums of `T_k(𝒜 + 𝒞)` at the
  nested phases are at most `C_T`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.3 (eq:rg-domain-charge-conditions, eq:rg-total-imaginary-curvature-bounds) and §7
  (thm:reconstruction (ii)).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {M : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [NeZero N] in
/-- A difference bound `n |n (B(y + e_α) - B(y))| ≤ t` gives `|B(y + e_α) - B(y)| ≤ t / n²`. -/
theorem norm_sub_le_div_sq {m : ℕ} {B : LatticeLink (ι → ZMod m) ι → ℂ} {y : ι → ZMod m}
    {α μ : ι} {t : ℝ}
    (h : (n : ℝ) * ‖(n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤ t) :
    ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖ ≤ t / (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [norm_mul, Complex.norm_natCast] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith

omit [Fintype ι] in
/-- **The curl of a field with small differences at `x`**: if the two differences at `x` are at
most `c`, the curl on the plaquette `(x; μ ν)` is at most `2 c`. -/
theorem norm_curl_le {m : ℕ} {B : LatticeLink (ι → ZMod m) ι → ℂ} {x : ι → ZMod m} {μ ν : ι}
    {c : ℝ} (h₁ : ‖B ⟨x + Pi.single μ 1, ν⟩ - B ⟨x, ν⟩‖ ≤ c)
    (h₂ : ‖B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩‖ ≤ c) :
    ‖B ⟨x, μ⟩ + B ⟨x + Pi.single μ 1, ν⟩ - B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, ν⟩‖ ≤ 2 * c := by
  have e : B ⟨x, μ⟩ + B ⟨x + Pi.single μ 1, ν⟩ - B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, ν⟩ =
      (B ⟨x + Pi.single μ 1, ν⟩ - B ⟨x, ν⟩) - (B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩) := by ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

omit [Fintype ι] in
/-- **Gradients have no curl**, on every ordered pair of directions and complexified
(`curl_gradient` is the real form on the plaquettes `μ < ν`). -/
theorem gradient_curl_eq_zero {m : ℕ} (χ : (ι → ZMod m) → ℝ) (x : ι → ZMod m) (μ ν : ι) :
    (gradient (Pi.single · 1) χ ⟨x, μ⟩ : ℂ) +
        (gradient (Pi.single · 1) χ ⟨x + Pi.single μ 1, ν⟩ : ℂ) -
      (gradient (Pi.single · 1) χ ⟨x + Pi.single ν 1, μ⟩ : ℂ) -
        (gradient (Pi.single · 1) χ ⟨x, ν⟩ : ℂ) = 0 := by
  simp only [gradient_apply, LatticeLink.target]
  push_cast
  rw [add_right_comm x (Pi.single μ 1) (Pi.single ν 1)]
  ring

omit [NeZero N] in
/-- **The imaginary part of the total connection** ([RN1, eq:rg-total-imaginary-curvature-bounds]):
on `R̃_k × 𝔛_k`, `|q Im (𝒜 + 𝒞)| ≤ |q| (θ₁ + t₁) / n` on every link. -/
theorem norm_mul_im_le_of_mem_connectionDomain {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) (q : ℝ)
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    ‖q * (ζ.1 l + ζ.2 l).im‖ ≤ |q| * (θ₁ + t₁) / n := by
  obtain ⟨⟨B₀, B₁, hB, hre, hB₁, -⟩, hC⟩ := bounds_of_mem_connectionDomain hζ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h1 : (n : ℝ) * ‖B₁ l‖ ≤ θ₁ := hB₁.1 l.site (Set.mem_univ _) l.dir (Set.mem_univ _)
  have h2 : (n : ℝ) * ‖ζ.2 l‖ ≤ t₁ := hC.1 l.site l.dir
  have him : (ζ.1 l + ζ.2 l).im = (B₁ l).im + (ζ.2 l).im := by
    rw [hB, Pi.add_apply, Complex.add_im, Complex.add_im, hre, zero_add]
  rw [him, Real.norm_eq_abs, abs_mul, le_div_iff₀ hn]
  have h3 : |(B₁ l).im + (ζ.2 l).im| ≤ ‖B₁ l‖ + ‖ζ.2 l‖ :=
    (abs_add_le _ _).trans (add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _))
  calc |q| * |(B₁ l).im + (ζ.2 l).im| * n ≤ |q| * ((‖B₁ l‖ + ‖ζ.2 l‖) * n) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hn.le) (abs_nonneg q)
    _ ≤ |q| * (θ₁ + t₁) := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg q)

/-- **The curvature of the total connection** ([RN1, eq:rg-total-imaginary-curvature-bounds]): on
`R̃_k × 𝔛_k` with balls of radius `R ≥ 1`, `|q d(𝒜 + 𝒞)| ≤ |q| (4 θ₂ + 2 t₂) / n²` on every
plaquette: `2 θ₂` from the local real representative (`dA₀ = dA^b`), `2 θ₂` from the global
small field and `2 t₂` from `𝒞`. -/
theorem norm_mul_curl_le_of_mem_connectionDomain {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ} (hM : 0 < M)
    (hR : 1 ≤ R)
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) (q : ℝ) (x : ι → ZMod (n * N))
    (μ ν : ι) :
    ‖(q : ℂ) * ((ζ.1 + ζ.2) ⟨x, μ⟩ + (ζ.1 + ζ.2) ⟨x + Pi.single μ 1, ν⟩ -
      (ζ.1 + ζ.2) ⟨x + Pi.single ν 1, μ⟩ - (ζ.1 + ζ.2) ⟨x, ν⟩)‖ ≤
      |q| * (4 * θ₂ + 2 * t₂) / (n : ℝ) ^ 2 := by
  obtain ⟨⟨B₀, B₁, hB, -, hB₁, hloc⟩, hC⟩ := bounds_of_mem_connectionDomain hζ
  obtain ⟨ν₀, hν₀⟩ := hloc (torusBlockIndex n N x)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  by_cases hμν : μ = ν
  · -- a degenerate plaquette has no curl
    subst hμν
    have hθ₂ : 0 ≤ θ₂ := le_trans (by positivity)
      (hB₁.2.1 x (Set.mem_univ _) μ (Set.mem_univ _) μ (Set.mem_univ _) (Set.mem_univ _))
    have ht₂ : 0 ≤ t₂ := le_trans (by positivity) (hC.2 x μ μ)
    have e : (ζ.1 + ζ.2) ⟨x, μ⟩ + (ζ.1 + ζ.2) ⟨x + Pi.single μ 1, μ⟩ -
        (ζ.1 + ζ.2) ⟨x + Pi.single μ 1, μ⟩ - (ζ.1 + ζ.2) ⟨x, μ⟩ = 0 := by ring
    rw [e, mul_zero, norm_zero]
    positivity
  set D : LatticeLink (ι → ZMod (n * N)) ι → ℂ :=
    fun l ↦ B₀ l - (gradient (Pi.single · 1) ν₀ l : ℂ) with hD
  have hx := mem_enlargedCube_torusBlockIndex hM (by linarith) x
  have hxμ := add_single_mem_enlargedCube_torusBlockIndex hM hR x μ
  have hxν := add_single_mem_enlargedCube_torusBlockIndex hM hR x ν
  -- the three curls
  have hxμν := add_single_add_single_mem_enlargedCube_torusBlockIndex hM hR x hμν
  have hxνμ := add_single_add_single_mem_enlargedCube_torusBlockIndex hM hR x (Ne.symm hμν)
  have cD := norm_curl_le (B := D) (x := x) (μ := μ) (ν := ν) (c := θ₂ / (n : ℝ) ^ 2)
    (norm_sub_le_div_sq (hν₀.2.1 x hx μ hxμ ν hxν hxμν))
    (norm_sub_le_div_sq (hν₀.2.1 x hx ν hxν μ hxμ hxνμ))
  have c1 := norm_curl_le (B := B₁) (x := x) (μ := μ) (ν := ν) (c := θ₂ / (n : ℝ) ^ 2)
    (norm_sub_le_div_sq (hB₁.2.1 x (Set.mem_univ _) μ (Set.mem_univ _) ν (Set.mem_univ _)
      (Set.mem_univ _)))
    (norm_sub_le_div_sq (hB₁.2.1 x (Set.mem_univ _) ν (Set.mem_univ _) μ (Set.mem_univ _)
      (Set.mem_univ _)))
  have c2 := norm_curl_le (B := ζ.2) (x := x) (μ := μ) (ν := ν) (c := t₂ / (n : ℝ) ^ 2)
    (norm_sub_le_div_sq (hC.2 x μ ν)) (norm_sub_le_div_sq (hC.2 x ν μ))
  have hg := gradient_curl_eq_zero ν₀ x μ ν
  have hsplit : (ζ.1 + ζ.2) ⟨x, μ⟩ + (ζ.1 + ζ.2) ⟨x + Pi.single μ 1, ν⟩ -
      (ζ.1 + ζ.2) ⟨x + Pi.single ν 1, μ⟩ - (ζ.1 + ζ.2) ⟨x, ν⟩ =
      (D ⟨x, μ⟩ + D ⟨x + Pi.single μ 1, ν⟩ - D ⟨x + Pi.single ν 1, μ⟩ - D ⟨x, ν⟩) +
      (B₁ ⟨x, μ⟩ + B₁ ⟨x + Pi.single μ 1, ν⟩ - B₁ ⟨x + Pi.single ν 1, μ⟩ - B₁ ⟨x, ν⟩) +
      (ζ.2 ⟨x, μ⟩ + ζ.2 ⟨x + Pi.single μ 1, ν⟩ - ζ.2 ⟨x + Pi.single ν 1, μ⟩ - ζ.2 ⟨x, ν⟩) := by
    simp only [hD, Pi.add_apply, hB]
    linear_combination hg
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add cD c1))
    c2)
  calc |q| * ‖_‖ ≤ |q| * (2 * (θ₂ / (n : ℝ) ^ 2) + 2 * (θ₂ / (n : ℝ) ^ 2) +
        2 * (t₂ / (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hsum (abs_nonneg q)
    _ = |q| * (4 * θ₂ + 2 * t₂) / (n : ℝ) ^ 2 := by
        field_simp
        ring

omit [NeZero N] in
/-- **The cubical form of the imaginary bound**: for the cubical field `A` of the total
connection, `‖q Im A‖ ≤ |q| (θ₁ + t₁) / n` on every `1`-cell. -/
theorem norm_mul_im_cubical_le {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) (q : ℝ)
    {A : CubicalCell (ι → ZMod (n * N)) ι 1 → ℂ}
    (hA : ∀ y μ, A (CubicalCell.linkEquiv (y, μ)) = ζ.1 ⟨y, μ⟩ + ζ.2 ⟨y, μ⟩)
    (c : CubicalCell (ι → ZMod (n * N)) ι 1) :
    ‖q * (A c).im‖ ≤ |q| * (θ₁ + t₁) / n := by
  obtain ⟨⟨y, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
  rw [hA]
  exact norm_mul_im_le_of_mem_connectionDomain hζ q ⟨y, μ⟩

/-- **The cubical form of the curvature bound**: for the cubical field `A` of the total
connection, `‖q dA‖ ≤ |q| (4 θ₂ + 2 t₂) / n²` on every `2`-cell (`coboundary_one_apply`). -/
theorem norm_mul_coboundary_le {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ} (hM : 0 < M)
    (hR : 1 ≤ R)
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) (q : ℝ)
    {A : CubicalCell (ι → ZMod (n * N)) ι 1 → ℂ}
    (hA : ∀ y μ, A (CubicalCell.linkEquiv (y, μ)) = ζ.1 ⟨y, μ⟩ + ζ.2 ⟨y, μ⟩)
    (P : CubicalCell (ι → ZMod (n * N)) ι 2) :
    ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ (Pi.single ν 1 : ι → ZMod (n * N))) 1 A P‖ ≤
      |q| * (4 * θ₂ + 2 * t₂) / (n : ℝ) ^ 2 := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := CubicalCell.plaquetteEquiv.surjective P
  rw [CubicalCochain.coboundary_one_apply A x h, hA, hA, hA, hA]
  exact norm_mul_curl_le_of_mem_connectionDomain hM hR hζ q x μ ν

section ThreeDim

open AffineSignedPerm EuclideanSpace

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))}
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

/-- **[RN1, eq:rg-reconstruction-coefficient-bound] on `R̃_k + 𝔛_k`**: in three dimensions, for
`(𝒜, 𝒞) ∈ R̃_k × 𝔛_k` at scale `L^k` (balls of radius `R ≥ 1`) and the cubical field `A` of
`𝒜 + 𝒞`, the charge conditions `|q| (θ₁ + t₁) ≤ 1`, `|q| (4 θ₂ + 2 t₂) ≤ 1`
(eq:rg-domain-charge-conditions) give coefficient row sums of `T_k(𝒜 + 𝒞)` at the nested phases
at most `C_T`. -/
theorem sum_norm_reconstructionC_le_constant_of_mem_connectionDomain
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1) {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ} (hM : 0 < M)
    (hR : 1 ≤ R)
    {ζ : (LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) → ℂ) ×
      (LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) → ℂ)}
    (hζ : ζ ∈ connectionDomain (L ^ k) N' M R θ θ₁ θ₂ θ₃ t₁ t₂) {q : ℝ}
    (h𝔦 : |q| * (θ₁ + t₁) ≤ 1) (hqd : |q| * (4 * θ₂ + 2 * t₂) ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ}
    (hA : ∀ y μ, A (CubicalCell.linkEquiv (y, μ)) = ζ.1 ⟨y, μ⟩ + ζ.2 ⟨y, μ⟩)
    {b μ b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) :
    ∑ c, ‖reconstructionC p γ w ρ (torusCoarse (L ^ k) N') ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q A) (nestedPhase p q A) a c‖ ≤ reconstructionRowConstant L b₀ := by
  have hn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (L ^ k)
  have hIm : ∀ l, ‖q * (A l).im‖ ≤ |q| * (θ₁ + t₁) / (L : ℝ) ^ k := fun l ↦ by
    simpa only [Nat.cast_pow] using norm_mul_im_cubical_le hζ q hA l
  have hd : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        |q| * (4 * θ₂ + 2 * t₂) / (L : ℝ) ^ (2 * k) := fun P ↦ by
    have h := norm_mul_coboundary_le hM hR hζ q hA P
    rwa [Nat.cast_pow, ← pow_mul', ← funext hp] at h
  have h𝔦0 : 0 ≤ |q| * (θ₁ + t₁) := by
    have h := (norm_nonneg _).trans (norm_mul_im_le_of_mem_connectionDomain hζ q ⟨0, 0⟩)
    rwa [le_div_iff₀ hn, zero_mul] at h
  have hqd0 : 0 ≤ |q| * (4 * θ₂ + 2 * t₂) := by
    have h := (norm_nonneg _).trans (norm_mul_curl_le_of_mem_connectionDomain hM hR hζ q 0 0 0)
    rwa [le_div_iff₀ (by positivity), zero_mul] at h
  exact sum_norm_reconstructionC_nestedPhase_le_constant hp hL hL1 hN' hw hγ hγγ hs hw3 hρ h𝔦0 h𝔦
    hqd0 hqd hIm hd hb₀ hb hμ0 hμ1 a

end ThreeDim

end AbelianGauge.Extraction
