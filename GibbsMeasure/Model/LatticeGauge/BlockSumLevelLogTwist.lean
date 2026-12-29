/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAveragedTwist
public import GibbsMeasure.Model.LatticeGauge.TowerLineJet
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The averaged perturbation `B_n` of CMP 99b (3.79)–(3.81) on the curl-aware ball

Said first: the objects are the carrier's averaged fields `levelFieldN` (the block average (0.4) of
T. Bałaban, CMP 109 (1987), iterated, a READING of the print's `Ūⁿ` over CMP 98 (42)) and the
carrier's `levelCoord U n Y = arg (Ūⁿ(exp (i Y) U) Ūⁿ(U)⁻¹)`, the print's `B_n` at HERMITIAN
fields. WEAKER than the print in the hypotheses: the bound on `B_n` here uses BOTH inequalities of
the domain (3.37) (CMP 99b extract A.md:303, `|A'| < α₁ (L^j η)^{-1}` and
`|∇_U^η A'| < α₁ (L^j η)^{-2}`, the second in the carrier's form of the plain lattice curl of the
fine field), while the print asks only the FIRST for it ("on configurations satisfying the first
inequality in (3.37)", extract B.md:317); the background is `exp (i Z₀)` with `Z₀` in the
curl-aware ball of the whole torus (the print's (3.35), extract A.md:289–291, asks this in a gauge
of each cube only); the whole tower is at the spacing `η` with `L^K η ≤ 1`; the constants depend on
`d`, `L` and the colour algebra.

* `exists_levelFieldN_twistField_eq_unitaryField_levelLogC`: **the two towers agree** at Hermitian
  fields of the curl-aware ball: the averaged fields of `exp (i Z₀)` and of `exp (i Y) exp (i Z₀)`
  are the exponentials of the complex coarse-log tower `levelLogC` of `Z₀` and of Bałaban's chart
  `mulChart Z₀ Y` (a form of `exists_levelLogC_mulChart_curlBall`, at the background as well);
* `exists_levelCoord_eq_relativeLevelLogC_and_norm_le`: **the print's `B_n` is the relative
  average** of CMP 99a (1.20) at the level (`relativeLevelLogC`), and
  `‖B(c)‖ ≤ C s L^{K-m} η` on every link `c` of every level `m` (the print's
  `|B_n| < O(1) α₁ Lⁿ ξ`, B.md:317, with CMP 98 Proposition 6, extract E.md:41–45);
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall`: REDUCTION, CMP 99b
  (3.81) at `U' U = exp (i Y') U` with the loops, the ratio and the bound on `B_n` discharged;
  the two bounds (143) stay premises, asked at every link of each level.
-/

@[expose] public section

open Finset Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section CurlBall

variable {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: about the carrier's averaged fields `levelFieldN` (a READING of the print's `Ūⁿ`
over the block average (0.4)) and the complex coarse-log tower `levelLogC`, at HERMITIAN fields of
the curl-aware ball of the whole torus (links at most `η r`, curls at most `η² r`), the whole
tower with `L^K η ≤ 1`; the radius depends on `d`, `L`, the colour algebra and `ε`.

**The two towers agree on the curl-aware ball** (CMP 98 Propositions 4 and 6, extract
D.md:225 and E.md:41, in Bałaban's chart): for `L ≥ 2` and `ε > 0` there is `r > 0`, chosen before
the volume, the depth, the spacing and the fields, such that for Hermitian `Z₀`, `Y` with links at
most `η r` and curls at most `η² r`, at every level `m ≤ K` the averaged field of `exp (i Z₀)` is
`exp (i levelLogC Z₀ m)` and that of `exp (i Y) exp (i Z₀)` is
`exp (i levelLogC (mulChart Z₀ Y) m)`, both generators Hermitian with links at most
`L^{K-m} η ε`. -/
theorem exists_levelFieldN_twistField_eq_unitaryField_levelLogC (hL : 2 ≤ L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ Z₀ Y : FineField ι A L N K,
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * r) →
      ∀ m (hm : m ≤ K),
        (∀ l, ‖levelLogC A L N K (fun l ↦ (Z₀ l : A)) ⟨m, Nat.lt_succ_of_le hm⟩ l‖ ≤
          (L : ℝ) ^ (K - m) * η * ε) ∧
        (∀ l, ‖levelLogC A L N K (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)))
          ⟨m, Nat.lt_succ_of_le hm⟩ l‖ ≤ (L : ℝ) ^ (K - m) * η * ε) ∧
        (∃ h : fieldStar (levelLogC A L N K (fun l ↦ (Z₀ l : A)) ⟨m, Nat.lt_succ_of_le hm⟩) =
            levelLogC A L N K (fun l ↦ (Z₀ l : A)) ⟨m, Nat.lt_succ_of_le hm⟩,
          levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m = unitaryField _ h) ∧
        ∃ h : fieldStar (levelLogC A L N K (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)))
            ⟨m, Nat.lt_succ_of_le hm⟩) = levelLogC A L N K (mulChart (fun l ↦ (Z₀ l : A))
              (fun l ↦ (Y l : A))) ⟨m, Nat.lt_succ_of_le hm⟩,
          levelFieldN A L N K (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y) m =
            unitaryField _ h := by
  obtain ⟨ρB, hρB, CB, -, ρ₁, -, -, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨r₀, hr₀, H⟩ := exists_levelLogC_mulChart_curlBall (ι := ι) A L hL hε
  refine ⟨min r₀ ρB, lt_min hr₀ hρB,
    fun N _ hN K η hη hσ Z₀ Y hZl hZc hYl hYc m hm ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hr₀' : min r₀ ρB ≤ r₀ := min_le_left _ _
  have hrB : min r₀ ρB ≤ ρB := min_le_right _ _
  have hZl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(Z₀ l : A)‖ ≤ η * r₀ :=
    (hZl l).trans (mul_le_mul_of_nonneg_left hr₀' hη.le)
  have hZc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r₀ :=
    (hZc p).trans (mul_le_mul_of_nonneg_left hr₀' (sq_nonneg η))
  have hYl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(Y l : A)‖ ≤ η * r₀ :=
    (hYl l).trans (mul_le_mul_of_nonneg_left hr₀' hη.le)
  have hYc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * r₀ :=
    (hYc p).trans (mul_le_mul_of_nonneg_left hr₀' (sq_nonneg η))
  have h0l (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ ≤ η * r₀ := by
    rw [Pi.zero_apply, norm_zero]
    positivity
  have h0c (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) p‖ ≤
        η ^ 2 * r₀ := by
    have e : curlC (Pi.single · 1) (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) p = 0 := by
      simp [curlC_eq_sub]
    rw [e, norm_zero]
    positivity
  have hZB (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(Z₀ l : A)‖ ≤ ρB :=
    (hZl l).trans ((mul_le_of_le_one_left (lt_min hr₀ hρB).le hη1).trans hrB)
  have hm0 : mulChart (fun l ↦ (Z₀ l : A)) 0 = fun l ↦ (Z₀ l : A) := by
    funext l
    exact (hB (fun l ↦ (Z₀ l : A)) 0 l (hZB l)
      (by rw [Pi.zero_apply, norm_zero]; exact hρB.le)).2.2.2
  have hzero : (fun l ↦ ((0 : FineField ι A L N K) l : A)) = 0 := by
    funext l
    simp
  have hU0 : (fun l ↦ selfAdjoint.expUnitary ((0 : FineField ι A L N K) l) *
      selfAdjoint.expUnitary (Z₀ l)) = fun l ↦ selfAdjoint.expUnitary (Z₀ l) := by
    funext l
    rw [Pi.zero_apply, selfAdjoint.expUnitary_zero, one_mul]
  obtain ⟨hb0, -, h0⟩ := H N K η hη hN hσ (fun l ↦ (Z₀ l : A)) 0 hZl' hZc' h0l h0c
  obtain ⟨hb1, -, h1⟩ := H N K η hη hN hσ (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) hZl' hZc'
    hYl' hYc'
  refine ⟨fun l ↦ ?_, fun l ↦ hb1 ⟨m, Nat.lt_succ_of_le hm⟩ l, ?_, h1 Z₀ Y rfl rfl m hm⟩
  · have h := hb0 ⟨m, Nat.lt_succ_of_le hm⟩ l
    rwa [hm0] at h
  · obtain ⟨hh, e⟩ := h0 Z₀ 0 rfl hzero m hm
    rw [hU0] at e
    obtain ⟨hh', e'⟩ := exists_unitaryField_eq_of_eq hh
      (congrArg (fun Z ↦ levelLogC A L N K Z ⟨m, Nat.lt_succ_of_le hm⟩) hm0.symm)
    exact ⟨hh', e.trans e'⟩

variable (L) in
/-- Said first: about the carrier's `levelCoord` over the block average (0.4) (a READING), on
HERMITIAN fields. A THEOREM, certified on its statement and binders (the proof was not read). The
print, CMP 99b PDF p. 406: the averages `Ũ′ⁿ` (a TILDE: the average of `U′U` relative to that of
`U`) are analytic 'on configurations satisfying the first inequality in (3.37)', and 'Denoting `Ũ′ⁿ
= exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`'; `levelCoord` is the logarithm of that relative
average. WEAKER THAN THE PRINT: BOTH inequalities of (3.37), the second as the plain curl (the
print: the first only); the background in the curl-aware ball of the whole torus in one gauge (the
print: (3.35) per cube); Hermitian fields and no analyticity; `L^K η ≤ 1`; the constant depends on
`d`, `L` and the colour algebra. `r` and `C` are bound after the dimension type, the algebra and `L`
only.

Said first: about the carrier's `levelCoord` (the print's `B_n` at HERMITIAN fields, a READING
over the block average (0.4)) and the relative average `relativeLevelLogC` of CMP 99a (1985), 75,
(1.20) at a level of the tower, on the curl-aware ball of the whole torus; WEAKER than CMP 99b
extract B.md:317 in the hypotheses: BOTH inequalities of (3.37) (extract A.md:303; the second as
the plain lattice curl of `Y`, at most `η² s`) where the print asks the first only, and the
background `Z₀` in the curl-aware ball of radius `r` (the print's (3.35), extract A.md:289–291, in
one gauge of the whole torus); the constant depends on `d`, `L` and the colour algebra.

**The print's `B_n` is the relative average, and `|B_n| ≤ C s L^{K-m} η`** (CMP 99b extract
B.md:317, "Denoting `Ũ′ⁿ = exp i B_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`", with CMP 98 Proposition 6,
extract E.md:41–45, and Proposition 4, extract D.md:225): for `L ≥ 2` there are `r > 0` and `C ≥ 0`,
chosen before the volume, the depth, the spacing, the fields and `s`, such that for Hermitian `Z₀`
with links at most `η r` and curls at most `η² r` and Hermitian `Y` with links at most `η s` and
curls at most `η² s`, `s ≤ r`, on every link `c` of every level `m ≤ K`,
`levelCoord (exp (i Z₀)) m Y c = relativeLevelLogC Z₀ Y m c`, its norm is at most
`C s L^{K-m} η`, and the ratio `Ū^m(exp (i Y) exp (i Z₀))(c) Ū^m(exp (i Z₀))(c)⁻¹` is within `2`
of `1`. At the spacing `η = L^{-K}` the print's `α₁` is `s` and `L^{K-m} η = Lⁿ ξ` with `n = K - m`,
`ξ = L^{-K}`. -/
theorem exists_levelCoord_eq_relativeLevelLogC_and_norm_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ m (hm : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        (levelCoord (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m Y c : A) =
          relativeLevelLogC A L N K (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A))
            ⟨m, Nat.lt_succ_of_le hm⟩ c ∧
        ‖levelCoord (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m Y c‖ ≤
          C * s * ((L : ℝ) ^ (K - m) * η) ∧
        ‖((levelFieldN A L N K (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y) m c *
          (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m c)⁻¹ : unitary A) :
            A) - 1‖ < 2 := by
  obtain ⟨ρa, hρa, harg⟩ := exists_neg_I_smul_localLog_eq_argSelfAdjoint A
  obtain ⟨ra, hra, Ha⟩ := exists_levelFieldN_twistField_eq_unitaryField_levelLogC (ι := ι)
    (A := A) L hL hρa
  obtain ⟨rR, hrR, CR, hCR, HR⟩ := exists_relativeLevelLogC_region (ι := ι) A L hL
  refine ⟨min ra rR, lt_min hra hrR, CR, hCR,
    fun N _ hN K η hη hσ Z₀ Y s hs hsr hZl hZc hYl hYc m hm c ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hra' : min ra rR ≤ ra := min_le_left _ _
  have hrR' : min ra rR ≤ rR := min_le_right _ _
  have hσm : (L : ℝ) ^ (K - m) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K m)) hη.le).trans hσ
  obtain ⟨hb0, hb1, ⟨h₀, e₀⟩, ⟨h₁, e₁⟩⟩ := Ha N hN K η hη hσ Z₀ Y
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hra' hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hra' (sq_nonneg η)))
    (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') hη.le))
    (fun p ↦ (hYc p).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') (sq_nonneg η))) m hm
  have hle (x : ℝ) (hx : x ≤ (L : ℝ) ^ (K - m) * η * ρa) : x ≤ ρa := by
    have := mul_le_mul_of_nonneg_right hσm hρa.le
    linarith
  have key := harg ⟨_, congrFun h₁ c⟩ (-⟨_, congrFun h₀ c⟩) (hle _ (hb1 c))
    (by rw [NegMemClass.coe_neg, norm_neg]; exact hle _ (hb0 c))
  have hinv : (unitaryField _ h₀ c)⁻¹ = selfAdjoint.expUnitary (-⟨_, congrFun h₀ c⟩) :=
    expUnitary_inv _
  have hid : (levelCoord (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m Y c : A) =
      relativeLevelLogC A L N K (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A))
        ⟨m, Nat.lt_succ_of_le hm⟩ c := by
    change (Unitary.argSelfAdjoint
      (levelFieldN A L N K (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y) m c *
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m c)⁻¹) : A) = _
    rw [e₁, e₀, hinv]
    change (Unitary.argSelfAdjoint (selfAdjoint.expUnitary ⟨_, congrFun h₁ c⟩ *
      selfAdjoint.expUnitary (-⟨_, congrFun h₀ c⟩)) : A) = _
    rw [← key.2]
    simp only [relativeLevelLogC, mulChart, Pi.neg_apply, NegMemClass.coe_neg]
  have hreg := HR N (fun j ↦ (Set.univ : Set (ι → ZMod (towerSize L N j)))) hN K
    ⟨m, Nat.lt_succ_of_le hm⟩ Set.univ_nonempty (fun _ _ _ _ _ _ _ ↦ Set.mem_univ _) η hη hσm
    (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) s hs (hsr.trans hrR')
    (fun l _ ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hrR' hη.le))
    (fun p _ ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hrR' (sq_nonneg η)))
    (fun l _ ↦ hYl l) (fun p _ ↦ hYc p) c (Set.mem_univ _)
  refine ⟨hid, ?_, ?_⟩
  · change ‖(levelCoord (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m Y c : A)‖ ≤ _
    rw [hid]
    exact hreg.2.2.1
  · rw [e₁, e₀, hinv]
    exact key.1

variable (L) in
/-- Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 (a READING of the print's `Q_j(U)`), on HERMITIAN fields; WEAKER than CMP 99b
(3.81) (extract B.md:339) in the hypotheses: the fine perturbation `Y'` satisfies BOTH
inequalities of (3.37) (extract A.md:303; the print's bound on `B_n` asks the first only,
B.md:317), the background is `exp (i Z₀)` with `Z₀` in the curl-aware ball of the whole torus (the
print's (3.35), A.md:289–291, per cube); the constant depends on the colour algebra and on `K₀`.

REDUCTION. Its premises, named first: (b) the bound (143) in majorant form for the outer towers
at the averaged backgrounds `Ūⁿ(exp (i Z₀))`, (c) the bound (143) in majorant form for the inner
averages at `exp (i Y') exp (i Z₀)` ("The inequality (143) [5] implies", B.md:335). THE PREMISES
(b), (c) ARE ASKED AT EVERY LINK OF EACH LEVEL, as in the reduction it rests on; the row bound
(146) of CMP 98 supplies them only when the whole torus is one layer deep enough for the
blockings. The form with (b) at `c` and (c) on the cone of `c`, with (b), (c) discharged from the
row bound under the layer hypothesis on the corners, is
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers`. The loops of
the averaged backgrounds, the ratio of the averaged fields and the bound on the print's `B_n`
(B.md:317) are DISCHARGED here (from `exists_levelFieldN_twistField_eq_unitaryField_levelLogC`,
`exists_levelCoord_eq_relativeLevelLogC_and_norm_le` and the loops of a small background tower).

**CMP 99b (3.81) at `U' U = exp (i Y') exp (i Z₀)` on the curl-aware ball**: for `L ≥ 2` there are
`r > 0`, `C ≥ 0` and `C_B ≥ 0`, chosen before the volume, the depth, the spacing, the fields, `s`,
`i`, `Y` and `K₀`, such that `‖P_i(exp (i Y') U) Y (c) - P_i(U) Y (c)‖` is at most
`(2 d)² K₀² C L^{d-1} α Q_{K-i}''‖Y‖(c)` with `α = C_B s η L^{K-i}` (the print's `α₁` at the
spacing `η = L^{-(K-i)}`). -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N],
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y' : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ {i : ℕ}, i ≤ K → ∀ (Y : FineField ι A L N K) {K₀ : ℝ}, 0 ≤ K₀ →
      (∀ n ∈ Finset.Ico i K,
        ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
          (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
          ‖(towerBlockSumAverageNormalized contourFamily
              (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) i Z c' : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
              blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c')) →
      (∀ n ∈ Finset.Ico i K,
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
          ‖(towerBlockSumAverageNormalized contourFamily
              (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') (n + 1) Y l : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
            (CB * s * (η * (L : ℝ) ^ (K - i))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨rt, Ct, hrt, hCt, T⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_levelCoord (ι := ι)
      (A := A) L hL
  obtain ⟨rb, hrb, CB, hCB, HB⟩ := exists_levelCoord_eq_relativeLevelLogC_and_norm_le
    (ι := ι) (A := A) L hL
  obtain ⟨τ, hτ, hτρ⟩ := exists_pos_lt_of_continuous
    (f := fun τ : ℝ ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * τ) - 1) (by fun_prop)
    (by simp) hrt
  obtain ⟨ra, hra, Ha⟩ := exists_levelFieldN_twistField_eq_unitaryField_levelLogC (ι := ι)
    (A := A) L hL hτ
  have hrt' : 0 < rt / (CB + 1) := div_pos hrt (by positivity)
  refine ⟨min (min rb ra) (rt / (CB + 1)), lt_min (lt_min hrb hra) hrt', Ct, hCt, CB, hCB,
    fun N _ hN K η hη hσ Z₀ Y' s hs hsr hZl hZc hYl hYc i hiK Y K₀ hK₀ houter hinner c ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hrb' : min (min rb ra) (rt / (CB + 1)) ≤ rb := (min_le_left _ _).trans (min_le_left _ _)
  have hra' : min (min rb ra) (rt / (CB + 1)) ≤ ra := (min_le_left _ _).trans (min_le_right _ _)
  have hrt'' : min (min rb ra) (rt / (CB + 1)) ≤ rt / (CB + 1) := min_le_right _ _
  have hηi : η * (L : ℝ) ^ (K - i) ≤ 1 :=
    calc η * (L : ℝ) ^ (K - i) ≤ η * (L : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le
      _ = (L : ℝ) ^ K * η := mul_comm _ _
      _ ≤ 1 := hσ
  have hCs : CB * s ≤ rt :=
    calc CB * s ≤ CB * (rt / (CB + 1)) := mul_le_mul_of_nonneg_left (hsr.trans hrt'') hCB
      _ ≤ (CB + 1) * (rt / (CB + 1)) := mul_le_mul_of_nonneg_right (by linarith) hrt'.le
      _ = rt := by field_simp
  have hα0 : 0 ≤ CB * s * (η * (L : ℝ) ^ (K - i)) := by positivity
  have hαr : CB * s * (η * (L : ℝ) ^ (K - i)) ≤ rt :=
    calc CB * s * (η * (L : ℝ) ^ (K - i)) ≤ CB * s * 1 :=
          mul_le_mul_of_nonneg_left hηi (mul_nonneg hCB hs.le)
      _ = CB * s := mul_one _
      _ ≤ rt := hCs
  have hHa := Ha N hN K η hη hσ Z₀ Y'
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hra' hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hra' (sq_nonneg η)))
    (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') hη.le))
    (fun p ↦ (hYc p).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') (sq_nonneg η)))
  have hHB := HB N hN K η hη hσ Z₀ Y' s hs (hsr.trans hrb')
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hrb' hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hrb' (sq_nonneg η))) hYl hYc
  have hW : ∀ j, i ≤ j → j ≤ K → Unitary.toUnits ∘
      levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) j =
        expField (levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j) := by
    intro j _ hj
    obtain ⟨-, -, ⟨h₀, e₀⟩, -⟩ := hHa j hj
    rw [e₀, toUnits_comp_unitaryField, levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
  have hb : ∀ j, i ≤ j → j ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j l‖ ≤ τ := by
    intro j _ hj l
    rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
    refine ((hHa j hj).1 l).trans ?_
    have hσj : (L : ℝ) ^ (K - j) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ
    have := mul_le_mul_of_nonneg_right hσj hτ.le
    linarith
  have hloop : ∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ rt := fun n hn c' t ht ↦
    (norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq (fun l ↦ selfAdjoint.expUnitary (Z₀ l))
      (levelLogCN A L N K (fun l ↦ (Z₀ l : A))) hτ.le hW hb hτρ n (Finset.mem_Ico.1 hn).1
        (Finset.mem_Ico.1 hn).2 c' t ht).le
  have hp : (L : ℝ) ^ (K - i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hBn : ∀ n ∈ Finset.Ico i K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      ‖levelCoord (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (n + 1) Y' l‖ ≤
        CB * s * (η * (L : ℝ) ^ (K - i)) * (L : ℝ) ^ (K - (n + 1)) *
          ((L : ℝ) ^ (K - i))⁻¹ := fun n hn l ↦
    ((hHB (n + 1) (Finset.mem_Ico.1 hn).2 l).2.1).trans (le_of_eq (by
      rw [eq_mul_inv_iff_mul_eq₀ hp]
      ring))
  exact T N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y' hiK Y hK₀ hα0 hαr hloop
    (fun n hn l ↦ (hHB (n + 1) (Finset.mem_Ico.1 hn).2 l).2.2) hBn houter hinner c

end CurlBall

end LatticeGauge
