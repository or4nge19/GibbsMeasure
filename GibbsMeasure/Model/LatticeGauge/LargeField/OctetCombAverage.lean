/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetCombBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetPlainAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageStep

/-!
# The averaged octet datum `V = M_{𝐁^□_n}(W)`: (eq:octet-comb-datum)

YM3_main.tex @5d883a6, (eq:octet-comb-datum) (L40329–40340) and its verification
(L40343–40377): with `g(x) = 𝐔(Γ_{y₀,x})`, `W = 𝐔^g` and `V = M_{𝐁^□_n}(W)`, "for sufficiently
small `a_□ = a_□(L) > 0`, if `𝐔 = e^{iη_n A′} U` satisfies the simple bounds `(α₀, α₁)` on `Z` and
`(LM)³ (α₀ + α₁) ≤ a_□`, then `M_{𝐁^□_n}(𝐔) = V^v`, `|V - I| < K_□ M α₀`, […]", `K_□ = 5 C_Q`,
`v = g⁻¹|_{𝐁^□_n}`.

* `det_coe_octetCombField`: the comb-gauged field of a special field is special (the comb gauge
  is a product of the field and its inverses);
* `finestComplexAverage_sub_one_lt_octetBound`: `norm_complexLevelAverage_sub_one_lt_octetBound`
  for the complex average `finestComplexAverage` of a link of level `i` (its determining links are
  the links of the finest level in the blocks of its end points);
* `norm_octetRow_sub_one_lt`: **the second clause of (eq:octet-comb-datum)** at the octet
  objects: on every reduced row `b ∈ 𝐁^□_k` of the octet tower at depth `k` (`octetTower`,
  `reducedRows`), `V(b) = M_{𝐁^□_k}(W)(b)` — the average read by `octetRowLog` — is defined and
  `|V(b) - I| < K_□ M α₀`, at `a_□ = min {1/1000, c_plain/34}`; `_of_mem_octetWindowDomain`: the
  same on the window domain; `octetRow_hypotheses_vacuum`: the witness of its hypotheses;
* `norm_octetRowLog_lt`: **the logarithm estimate** `|B_V| < (11/10) K_□ M α₀` of the row datum
  `B_V = i⁻¹ log V = octetRowLog`; `_of_innerRadius`: the printed `sup|B_V| ≤ b_V < 6KMA₀/5` of
  prop:inner-substitution at the window radius `α₀ = (1 + 2β_s) A₀`.

The proof (L40354–40377): the determining links of a row are inner bonds of `Z = □^{∼5}` (the
octet tower is separated, `mem_of_towerIndex_mem_reducedRows`), where the comb bound
`|W - I| ≤ 30 (M/L) α₀ η_k` holds (`norm_octetCombField_sub_one_le`), and `η_k ≤ L^{-(k-i)}` on a
row of level `i`; Proposition I-27-78 at the flat base then gives `|V - I| ≤ 16.5 C_Q (M/L) α₀`
(`norm_complexLevelAverage_sub_one_lt_octetBound`), below the printed `37 C_Q (M/L) α₀`.

The first clause (L40357–40373: "let `u` be the real comb and put `g' = g u⁻¹ = e^{iλ}`. […]
Averaging covariance holds there"):

* `triplePair_fst_zero`: the pair of a real triple `(U, 0, 𝐉)` is `U`;
* `complexLevelAverage_gaugeTransform_mul_of_near_one`,
  `finestComplexAverage_gaugeTransform_mul_of_near_one`: the iterated complex average is covariant
  under `g' u`, `u` unitary (`complexLevelAverage_gaugeTransform_unitary`) and `g'` near the
  identity (`complexLevelAverage_gaugeTransform_of_near_one`), on a field with `X^u` near the
  identity;
* `norm_octetCombGauge_mul_inv_sub_one_le`: `g' = g u⁻¹` and its inverse are within
  `e^{13 d (M/L) α₁} - 1` of `1` on `Z`;
* `norm_gaugeTransform_octetCombGauge_sub_one_le`: `𝐔^u` is special and within
  `e^{η_k (α₁ + 30 (M/L) α₀)} - 1` of `1` on the bonds of `Z` (the comb bound at the real field);
* `finestComplexAverage_octetRow_eq_gaugeTransform`: **the first clause** at the octet rows,
  `M_{𝐁^□_k}(𝐔)(b) = V^v(b)`, at `a_□ = min {1/1000, c_plain/34, r_st²/8000}`;
  `octetRowCovariance_hypotheses_vacuum`: the witness of its hypotheses;
* `octetCombDatum_of_mem_octetWindowDomain`: **(eq:octet-comb-datum)** on the window domain, the
  four clauses at one `a_□`.

The holomorphy and the commutations stated after the display (L40339–40342) are owed (lgt
Divergences YM3-STEP-PROGRAMME, R21-1).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] in
/-- **The comb-gauged field of a special field is special** (L40322–40325): if `det 𝐔 = 1` on
every bond, then `det W = 1` for `W = 𝐔^g` (`octetCombField`): `det g(x) = 1`, the comb gauge being
a product of the `𝐔(b)` and their inverses (`map_pathHolonomy`, `map_gaugeTransform` at `det`). -/
theorem det_coe_octetCombField (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (N K k : ℕ) (q : Cubes ι D.L N K D.M (k - 1))
    {U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, ((U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1)
    (l : LatticeLink (BareSite ι D.L N K) ι) :
    ((octetCombField D oc N K k q U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have h1 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘ U = 1 := by
    funext l
    ext
    simp [hU l]
  have h2 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘
      octetCombGauge D oc N K k q U = 1 := by
    funext x
    rw [Function.comp_apply, octetCombGauge, map_pathHolonomy, h1, pathHolonomy_one,
      Pi.one_apply]
  have h3 := congrFun (map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ)) (octetCombGauge D oc N K k q U) U) l
  rw [h1, h2, gaugeTransform_one] at h3
  simpa [octetCombField] using congrArg Units.val h3

/-- **The complex average of a special field is special** on its domain (`#n ≤ 3`):
`det_coe_complexLevelAverage_eq_one` read through `finestComplexAverage` (`1` above the finest
level). -/
theorem det_coe_finestComplexAverage_eq_one (hn : Fintype.card n < 4) {L N K i : ℕ} [NeZero L]
    [NeZero N] {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hW : ∀ l, (W l : Matrix n n ℂ).det = 1)
    (hdef : finestComplexAverageDefined L N K i W c) :
    ((finestComplexAverage L N K i W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  by_cases hi : i ≤ K
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
    simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte] at hdef ⊢
    have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
        (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
        complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e W) c →
          ((complexLevelAverage L N i k' (cast e W) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det =
            1 := by
      rintro k' rfl e
      simpa only [cast_eq] using det_coe_complexLevelAverage_eq_one hn i k hW
    exact gen (i + k - i) (by omega) _ hdef
  · simp [finestComplexAverage, hi]

/-- **`i⁻¹ log V` is traceless** for `V ∈ SL(n, ℂ)` within `1` of `1` (`#n ≤ 3`,
`Matrix.trace_seriesLog_eq_zero_of_det_eq_one`): its traceless part `toTraceless` has the norm
of `log V`. -/
theorem norm_toTraceless_neg_I_smul_seriesLog (hn : Fintype.card n < 4) {V : Matrix n n ℂ}
    (hV : ‖V - 1‖ < 1) (hdet : V.det = 1) :
    ‖toTraceless n ((-Complex.I) • seriesLog ℂ V)‖ = ‖seriesLog ℂ V‖ := by
  have htr := Matrix.trace_seriesLog_eq_zero_of_det_eq_one hV hdet hn
  rw [← Submodule.norm_coe, coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero
    (by rw [Matrix.trace_smul, htr, smul_zero]), norm_smul, norm_neg, Complex.norm_I, one_mul]

variable [Nonempty n]

/-- **The second clause of (eq:octet-comb-datum) for the complex average of a link** (a
reduction, as `norm_complexLevelAverage_sub_one_lt_octetBound`): if `W` is special and within
`30 (M/L) α₀ L^{-(K-i)}` of `1` on the links of the finest level `K` with both end points in the
blocks of the end points of a link `c` of level `i ≤ K` (the determining links `𝖣_{K-i}(c)`), with
`30 (M/L) α₀ ≤ 1/11`, `33 (M/L) α₀ < c_plain`, `M, α₀ > 0` and `L ≥ 4`, then the complex average
`V = finestComplexAverage W` is defined at `c` and `|V(c) - I| < K_□ M α₀`, `K_□ = 5 C_Q`. -/
theorem finestComplexAverage_sub_one_lt_octetBound {L N : ℕ} [NeZero L] [NeZero N] (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 4 ≤ L) {K i : ℕ} (hi : i ≤ K)
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      (W l : Matrix n n ℂ).det = 1 ∧
        ‖(W l : Matrix n n ℂ) - 1‖ ≤ 30 * (M / L) * α₀ / (L : ℝ) ^ (K - i))
    (h11 : 30 * (M / L) * α₀ ≤ 1 / 11)
    (hc : 33 * (M / L) * α₀ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    finestComplexAverageDefined L N K i W c ∧
      ‖((finestComplexAverage L N K i W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
        5 * plainAverageConstant (Fintype.card ι) L * M * α₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  have key := norm_complexLevelAverage_sub_one_lt_octetBound hN hd hn hL i k (W := W) (c := c)
    hM hα₀ (fun l hl ↦ by simpa only [Nat.add_sub_cancel_left] using hW l hl.1 hl.2) h11 hc
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e W) c ∧
        ‖((complexLevelAverage L N i k' (cast e W) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
          5 * plainAverageConstant (Fintype.card ι) L * M * α₀ := by
    rintro k' rfl e
    simpa only [cast_eq] using key
  exact gen (i + k - i) (by omega) _

/-- **The second clause of (eq:octet-comb-datum) at the octet objects** (YM3_main.tex @5d883a6,
L40329–40377: "`|V - I| < K_□ M α₀`", `V = M_{𝐁^□_n}(W)`, `K_□ = 5 C_Q`; three directions,
`G = SU(2)` (`#n ≤ 3`), `L ≥ 4`, the standing conditions on the powers of `L` (L37666–37670, L41409:
`R₁ 𝔐 ≥ L²`, `M₁ ≥ R₁ 𝔐`, `M ≥ M₁`, as exponents), `1 ≤ k ≤ K`, the cubes of `π_{k-1}` dividing
the torus, of side at least `13 M L^{k-1}` (from the source's side `≥ C_L M`, `C_L ≥ 8L`,
L38761)): for the comb-gauged field `W = 𝐔^g` (`octetCombField`, comb order `oc` of all
directions without repetition) of `𝐔 = e^{iη_k A′} U`, if `|∂𝐔 - 1| < α₀ η_k²` on the plaquettes
on `Z = □^{∼5}` and `|A′| < α₁` on the bonds meeting `Z` (the curvature inequality of (iii) and
clause (ii) of the simple bounds on `Z`), `α₀, α₁ > 0` and `(LM)³ (α₀ + α₁) ≤ a_□` at
`a_□ = min {1/1000, c_plain/34}` (the source's "sufficiently small `a_□ = a_□(L) > 0`", L40330),
then on every reduced row `b` of the octet tower at depth `k` (`𝐁^□_k`) the complex average
`V(b) = M_{𝐁^□_k}(W)(b)` read by `octetRowLog` is defined and `|V(b) - I| < K_□ M α₀`. -/
theorem norm_octetRow_sub_one_lt (D : ConstructionData ι n) [NeZero D.L] {oc : List ι}
    (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N] (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 4 ≤ D.L)
    (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34))
    (hcurv : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) P).1)
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    (r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k))) :
    finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k r.1
        (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
          (castLink _ _ l)) r.2.1 ∧
      ‖((finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
        (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
          (castLink _ _ l)) r.2.1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
        5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀ := by
  classical
  have hL2 : 2 ≤ D.L := by omega
  have hm : 2 ≤ D.m' := by omega
  have hT := towerSize_towerSize_sub (L := D.L) (N := N) hk
  have hR' : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐 := by
    rw [ConstructionData.𝔐_eq, ← pow_add]
    calc 2 * D.L ≤ D.L * D.L := Nat.mul_le_mul_right _ hL2
      _ = D.L ^ 2 := (sq _).symm
      _ ≤ D.L ^ (D.r₁' + D.𝔐') := Nat.pow_le_pow_right (by omega) (by omega)
  have hsep := isSeparatedTower_octetTower D N K k hk hL2 h𝔐 hM hs q
  -- the torus of the octet tower has side at least `13 L`
  have hN3 : 3 ≤ towerSize D.L N (K - k) := by
    have hML : D.L ^ 2 ≤ D.M := by
      rw [ConstructionData.M_eq]
      exact Nat.pow_le_pow_right (by omega) hm
    have h1 : towerSize D.L N K = D.L ^ k * towerSize D.L N (K - k) := by
      rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
    have hk' : D.L ^ k = D.L ^ (k - 1) * D.L := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have h2 : D.L ^ k * (13 * D.L) ≤ D.L ^ k * towerSize D.L N (K - k) := by
      rw [← h1]
      calc D.L ^ k * (13 * D.L) = 13 * (D.L ^ 2 * D.L ^ (k - 1)) := by rw [hk']; ring
        _ ≤ 13 * (D.M * D.L ^ (k - 1)) := by gcongr
        _ ≤ _ := h13
    have h3 := Nat.le_of_mul_le_mul_left h2 (pow_pos (NeZero.pos D.L) k)
    omega
  -- the real constants
  have hsm1 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤ 1 / 1000 := hsmall.trans (min_le_left _ _)
  have hsm2 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      plainAveragePerturbationRadius (Fintype.card ι) D.L / 34 :=
    hsmall.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
  have hM0 : 0 < D.M := pow_pos (NeZero.pos D.L) _
  have hM1 : (1 : ℝ) ≤ D.M := by exact_mod_cast hM0
  have hLM : (D.M : ℝ) / D.L ≤ ((D.L : ℝ) * D.M) ^ 3 := by
    have h1 : (D.M : ℝ) / D.L ≤ D.M := div_le_self (by positivity) hL1
    have h3 : (D.M : ℝ) ≤ D.L * D.M := le_mul_of_one_le_left (by positivity) hL1
    have h4 : (D.L : ℝ) * D.M ≤ ((D.L : ℝ) * D.M) ^ 3 := by
      calc (D.L : ℝ) * D.M = ((D.L : ℝ) * D.M) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL1 hM1) (by norm_num)
    exact h1.trans (h3.trans h4)
  have hx : (D.M : ℝ) / D.L * α₀ ≤ ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) :=
    mul_le_mul hLM (by linarith) hα₀.le (by positivity)
  have hcp := plainAveragePerturbationRadius_pos (Fintype.card ι) D.L
  have h11 : 30 * ((D.M : ℝ) / D.L) * α₀ ≤ 1 / 11 := by
    have : 30 * ((D.M : ℝ) / D.L) * α₀ = 30 * ((D.M : ℝ) / D.L * α₀) := by ring
    rw [this]
    linarith
  have hc : 33 * ((D.M : ℝ) / D.L) * α₀ <
      plainAveragePerturbationRadius (Fintype.card ι) D.L := by
    have : 33 * ((D.M : ℝ) / D.L) * α₀ = 33 * ((D.M : ℝ) / D.L * α₀) := by ring
    rw [this]
    linarith
  refine finestComplexAverage_sub_one_lt_octetBound (L := D.L) (N := towerSize D.L N (K - k))
    (K := k) (i := (r.1 : ℕ)) (c := r.2.1) hN3 hd hn hL (Nat.le_of_lt_succ r.1.2)
    (by positivity : (0 : ℝ) < D.M) hα₀ (fun l h₁ h₂ ↦ ⟨?_, ?_⟩) h11 hc
  · exact det_coe_octetCombField D oc N K k q (det_coe_triplePair_fst _ P) _
  · have hx₁ := (mem_octetTower_zero_iff D N K k q k).1
      (mem_of_towerIndex_mem_reducedRows hsep hR' r.2.2 h₁)
    have hx₂ := (mem_octetTower_zero_iff D N K k q k).1
      (mem_of_towerIndex_mem_reducedRows hsep hR' r.2.2 h₂)
    rw [castSite_add_single_of_eq hT] at hx₂
    refine (norm_octetCombField_sub_one_le D hoc hoc' hd hk1 hk hL2 hm hs h13 q hα₀ hα₁ hsm1
      hcurv hA (l := castLink _ _ l) hx₁ hx₂).trans ?_
    have hpow : (D.L : ℝ) ^ (k - (r.1 : ℕ)) ≤ (D.L : ℝ) ^ k :=
      pow_le_pow_right₀ hL1 (Nat.sub_le _ _)
    rw [levelSpacing, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity)

/-- **The second clause of (eq:octet-comb-datum) on the window domain** (L40312–40377): for
`P = (U, A′)` in the window domain on `Z = □^{∼5}` with radii `(α₀, α₁)` (`octetWindowDomain`),
under the hypotheses of `norm_octetRow_sub_one_lt`, `V = M_{𝐁^□_k}(W)` is defined on every
reduced row `b` of the octet tower at depth `k` and `|V(b) - I| < K_□ M α₀`. -/
theorem norm_octetRow_sub_one_lt_of_mem_octetWindowDomain (D : ConstructionData ι n)
    [NeZero D.L] {oc : List ι} (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {aorb : ℝ} {N K k : ℕ}
    [NeZero N] {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i}
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K)
    (hL : 4 ≤ D.L) (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34))
    {P : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)}
    (hP : P ∈ octetWindowDomain D oc aorb N K A k q α₀ α₁)
    (r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k))) :
    finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k r.1
        (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1
          (castLink _ _ l)) r.2.1 ∧
      ‖((finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
        (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1
          (castLink _ _ l)) r.2.1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
        5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀ :=
  norm_octetRow_sub_one_lt D hoc hoc' hd hn hk1 hk hL hR h𝔐 hM hs h13 q hα₀ hα₁ hsmall
    (P := (P.1, P.2, 0)) hP.2.2.2.1 (fun l hl ↦ hP.2.2.1.1 l hl) r

/-- **The logarithm estimate of (eq:octet-comb-datum) at the octet rows** (L40483–40484: "The
logarithm estimate in (eq:octet-comb-datum) gives `sup|B_V| ≤ b_V = (33/20) K_□ M A₀`"): under the
hypotheses of `norm_octetRow_sub_one_lt`, every component of the row datum
`B_V = i⁻¹ log V = octetRowLog` at depth `k` satisfies `|B_V(b)| < (11/10) K_□ M α₀`
(`|V - I| < K_□ M α₀ ≤ 1/11`, `V` special, `|log V| ≤ |V - I|/(1 - |V - I|)`); at the window
radius `α₀ = (1 + 2β_s) A₀` of prop:inner-substitution this is the printed bound
(`norm_octetRowLog_lt_of_innerRadius`). -/
theorem norm_octetRowLog_lt (D : ConstructionData ι n) [NeZero D.L] {oc : List ι}
    (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N] (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 4 ≤ D.L)
    (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34))
    (hcurv : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) P).1)
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    (r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k))) :
    ‖octetRowLog D N K k q k (octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1)
        r‖ < 11 / 10 * (5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀) := by
  obtain ⟨hdef, hV⟩ := norm_octetRow_sub_one_lt D hoc hoc' hd hn hk1 hk hL hR h𝔐 hM hs h13 q
    hα₀ hα₁ hsmall hcurv hA r
  -- `K_□ M α₀ ≤ 1/11`
  have hCQ := plainAverageConstant_pos (Fintype.card ι) D.L
  have hcinv := plainAveragePerturbationRadius_le_inv (Fintype.card ι) D.L
  have hsm2 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      plainAveragePerturbationRadius (Fintype.card ι) D.L / 34 :=
    hsmall.trans (min_le_right _ _)
  have hL4 : (4 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hM1 : (1 : ℝ) ≤ D.M := by exact_mod_cast pow_pos (NeZero.pos D.L) D.m'
  have h4M : 4 * (D.M : ℝ) ≤ ((D.L : ℝ) * D.M) ^ 3 := by
    have hLM1 : (1 : ℝ) ≤ (D.L : ℝ) * D.M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
    calc 4 * (D.M : ℝ) ≤ D.L * D.M := mul_le_mul_of_nonneg_right hL4 (by positivity)
      _ = ((D.L : ℝ) * D.M) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hLM1 (by norm_num)
  have hMα : 4 * ((D.M : ℝ) * α₀) ≤ (plainAverageConstant (Fintype.card ι) D.L)⁻¹ / 34 := by
    calc 4 * ((D.M : ℝ) * α₀) = (4 * D.M) * α₀ := by ring
      _ ≤ ((D.L : ℝ) * D.M) ^ 3 * α₀ := mul_le_mul_of_nonneg_right h4M hα₀.le
      _ ≤ ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hsm2.trans (div_le_div_of_nonneg_right hcinv (by norm_num))
  have h34 : plainAverageConstant (Fintype.card ι) D.L *
      ((plainAverageConstant (Fintype.card ι) D.L)⁻¹ / 34) = 1 / 34 := by
    field_simp
  have hy11 : 5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀ ≤ 1 / 11 := by
    have h1 := mul_le_mul_of_nonneg_left hMα hCQ.le
    rw [h34] at h1
    have h2 : 5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀ =
        5 / 4 * (plainAverageConstant (Fintype.card ι) D.L * (4 * ((D.M : ℝ) * α₀))) := by ring
    rw [h2]
    linarith
  -- the logarithm
  have hV1 := hV.trans_le (hy11.trans (by norm_num : (1 : ℝ) / 11 ≤ 1))
  have hdet := det_coe_finestComplexAverage_eq_one hn
    (fun l ↦ det_coe_octetCombField D oc N K k q (det_coe_triplePair_fst _ P) _) hdef
  refine (norm_toTraceless_neg_I_smul_seriesLog hn hV1 hdet).trans_lt ?_
  have hx0 := norm_nonneg (((finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
    (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
      (castLink _ _ l)) r.2.1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1)
  refine (norm_seriesLog_le hV1).trans_lt ?_
  generalize ‖((finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
    (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
      (castLink _ _ l)) r.2.1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ = x at hV hx0 ⊢
  generalize 5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀ = y at hV hy11 ⊢
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **`sup|B_V| ≤ b_V < 6KMA₀/5`** (prop:inner-substitution, L40444, L40483–40484: "The logarithm
estimate in (eq:octet-comb-datum) gives `sup|B_V| ≤ b_V = (33/20) K_□ M A₀ < 6KMA₀/5`"): at the
window radius `α₀ = (1 + 2β_s) A₀`, `β_s ≤ 1/4` (the source fixes `0 < β_s ≤ 1/4`, L40383),
`A₀ > 0`, and a constant `K ≥ 4 K_□` (the
source's `K = K^♯_tw ≥ max {4K_□, c_h, 1}`, L40386–40388), under the hypotheses of
`norm_octetRow_sub_one_lt`, every component of `B_V = octetRowLog` satisfies
`|B_V(b)| < (33/20) K_□ M A₀` and `(33/20) K_□ M A₀ < (6/5) K M A₀`. -/
theorem norm_octetRowLog_lt_of_innerRadius (D : ConstructionData ι n) [NeZero D.L] {oc : List ι}
    (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N] (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 4 ≤ D.L)
    (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34))
    (hcurv : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) P).1)
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    (r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k)))
    {βs A₀ Kt : ℝ} (hβ' : βs ≤ 1 / 4) (hA₀ : 0 < A₀) (hα : α₀ = (1 + 2 * βs) * A₀)
    (hKt : 4 * (5 * plainAverageConstant (Fintype.card ι) D.L) ≤ Kt) :
    ‖octetRowLog D N K k q k (octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1)
        r‖ < 33 / 20 * (5 * plainAverageConstant (Fintype.card ι) D.L) * D.M * A₀ ∧
      33 / 20 * (5 * plainAverageConstant (Fintype.card ι) D.L) * D.M * A₀ <
        6 / 5 * Kt * D.M * A₀ := by
  have h := norm_octetRowLog_lt D hoc hoc' hd hn hk1 hk hL hR h𝔐 hM hs h13 q hα₀ hα₁ hsmall
    hcurv hA r
  have hCQ := plainAverageConstant_pos (Fintype.card ι) D.L
  have hM0 : (0 : ℝ) < D.M := by exact_mod_cast pow_pos (NeZero.pos D.L) D.m'
  have hMA : 0 < (D.M : ℝ) * A₀ := mul_pos hM0 hA₀
  refine ⟨h.trans_le ?_, ?_⟩
  · rw [hα]
    have h1 : 11 / 10 * (5 * plainAverageConstant (Fintype.card ι) D.L * D.M *
        ((1 + 2 * βs) * A₀)) = 11 / 10 * (1 + 2 * βs) *
          (5 * plainAverageConstant (Fintype.card ι) D.L * ((D.M : ℝ) * A₀)) := by ring
    have h2 : 33 / 20 * (5 * plainAverageConstant (Fintype.card ι) D.L) * D.M * A₀ =
        33 / 20 * (5 * plainAverageConstant (Fintype.card ι) D.L * ((D.M : ℝ) * A₀)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h1 : 33 / 20 * (5 * plainAverageConstant (Fintype.card ι) D.L) * D.M * A₀ =
        33 / 80 * (4 * (5 * plainAverageConstant (Fintype.card ι) D.L)) * ((D.M : ℝ) * A₀) := by
      ring
    have h2 : 6 / 5 * Kt * D.M * A₀ = 6 / 5 * Kt * ((D.M : ℝ) * A₀) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right (by nlinarith) hMA

omit [Nonempty n] in
/-- **Witness of the hypotheses of `norm_octetRow_sub_one_lt`**: `a_□ = min {1/1000, c_plain/34}`
is positive, and the vacuum triple `(1, 0, 0)` satisfies the curvature bound and the potential
bound on `Z = □^{∼5}` for all radii `α₀, α₁ > 0` (the standing conditions: L = 13 in
`exists_constructionData_octetLocality`, the cubes in `dvd_towerSize_cubeSide`). -/
theorem octetRow_hypotheses_vacuum (D : ConstructionData ι n) [NeZero D.L] {N K k : ℕ}
    (q : Cubes ι D.L N K D.M (k - 1)) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < min (1 / 1000 : ℝ) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34) ∧
      PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
        (α₀ * levelSpacing D.L k ^ 2)
        (triplePair (levelSpacing D.L k) ((1, 0, 0) : Triple ι n (BareSite ι D.L N K))).1 ∧
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
        l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
          ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖(((((1, 0, 0) : Triple ι n (BareSite ι D.L N K)).2.1 l : tracelessSubmodule n) :
          Matrix n n ℂ))‖ < α₁ := by
  refine ⟨lt_min (by norm_num) (div_pos (plainAveragePerturbationRadius_pos _ _) (by norm_num)),
    fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · have hc : 0 < α₀ * levelSpacing D.L k ^ 2 :=
      mul_pos hα₀ (pow_pos (levelSpacing_pos (NeZero.pos D.L) k) 2)
    rw [triplePair_one_zero_zero]
    simpa [plaquetteHolonomy, squareHolonomy] using hc
  · simpa using hα₁

/-! ### The first clause: covariance under the complex comb gauge -/

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- **The pair of a real triple**: `𝐔 = U` for `(U, 0, 𝐉)` (`twistedField_zero`). -/
theorem triplePair_fst_zero {X : Type*} [AddCommGroup X] (η : ℝ) (U : RealConfig ι n X)
    (J : Form ι n X) :
    (triplePair η ((U, 0, J) : Triple ι n X)).1 =
      Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l) := by
  have h0 : (fun l : LatticeLink X ι ↦ (((0 : Form ι n X) l : tracelessSubmodule n) :
      Matrix n n ℂ)) = 0 := rfl
  simp only [triplePair, h0, twistedField_zero]

/-- **The complex iterate is covariant under a complex gauge `g' u`, `u` unitary and `g'` near the
identity** (YM3 L40357–40373: "let `u` be the real comb and put `g' = g u⁻¹ = e^{iλ}`. […]
Averaging covariance holds there"; I-3-55 for `u`, `complexLevelAverage_gaugeTransform_unitary`,
and `complexLevelAverage_gaugeTransform_of_near_one` for `g'`; `#n ≤ 3`, `L ≥ 2`): if `X^u` is
special and within `e^E - 1` of `1` on `𝖣_j(c)`, `g'` and its inverse are within `e^s - 1` of `1`
on the blocks `B^j(c₋) ∪ B^j(c₊)`, `L^j E ≤ r_st²/256` and `8 s ≤ r_st`, then the `j`-fold complex
averages of `X` and of `X^{g' u}` are defined at `c` and
`𝓜^j(X^{g' u})(c) = (g' u)(x₋) 𝓜^j(X)(c) (g' u)(x₊)⁻¹`, `x_±` the iterated block centres. -/
theorem complexLevelAverage_gaugeTransform_mul_of_near_one (hn : Fintype.card n < 4) {L N : ℕ}
    [NeZero L] [NeZero N] (hL : 2 ≤ L) (m j : ℕ)
    {X : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    {u : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ)}
    {g' : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {E s : ℝ} (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hX : ∀ l ∈ determiningLinks L N m j c,
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) X l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 ∧
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) X l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp E - 1)
    (hg' : ∀ y, (towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1) →
      ‖(g' y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(g' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hEr : (L : ℝ) ^ j * E ≤ straighteningRadius (Fintype.card ι) L ^ 2 / 256)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j X c ∧
      complexLevelAverageDefined (Matrix n n ℂ) L N m j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X) c ∧
      complexLevelAverage L N m j (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ (g' * (Unitary.toUnits ∘ u)) (levelEmbedN L N (m + j) m y))
          (complexLevelAverage L N m j X) c := by
  obtain ⟨hd1, hd2, hcov⟩ := complexLevelAverage_gaugeTransform_of_near_one hn hL m j hE hs hX
    hg' hEr hsr
  have hdX := (complexLevelAverageDefined_gaugeTransform_unitary_iff m j u).1 hd1
  have hU := (complexLevelAverage_gaugeTransform_unitary m j u hdX).2
  have hmul := gaugeTransform_mul LatticeLink.site (LatticeLink.target (Pi.single · 1)) g'
    (Unitary.toUnits ∘ u) X
  refine ⟨hdX, by rw [hmul]; exact hd2, ?_⟩
  rw [hmul, hcov, gaugeTransform_apply, gaugeTransform_apply, hU, gaugeTransform_apply]
  simp only [Function.comp_apply, Pi.mul_apply, levelGaugeN_eq u (Nat.le_add_right m j),
    mul_inv_rev, mul_assoc]

/-- **The covariance under `g' u` read on the finest level** (`finestComplexAverage`, a link `c` of
level `i ≤ K`; `complexLevelAverage_gaugeTransform_mul_of_near_one` at `K = i + (K - i)`): under
its hypotheses on the links and sites of the finest level whose tower index of level `i` is an end
point of `c`, the complex averages of `X` and of `X^{g' u}` are defined at `c` and
`M(X^{g' u})(c) = (g' u)(x₋) M(X)(c) (g' u)(x₊)⁻¹`. -/
theorem finestComplexAverage_gaugeTransform_mul_of_near_one (hn : Fintype.card n < 4)
    {L N : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) {K i : ℕ} (hi : i ≤ K)
    {X : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {u : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ)}
    {g' : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {E s : ℝ} (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) X l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 ∧
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) X l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp E - 1)
    (hg' : ∀ y, (towerIndex L N K i y = c.site ∨
        towerIndex L N K i y = c.site + Pi.single c.dir 1) →
      ‖(g' y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(g' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hEr : (L : ℝ) ^ (K - i) * E ≤ straighteningRadius (Fintype.card ι) L ^ 2 / 256)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    finestComplexAverageDefined L N K i X c ∧
      finestComplexAverageDefined L N K i (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X) c ∧
      finestComplexAverage L N K i (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ (g' * (Unitary.toUnits ∘ u)) (levelEmbedN L N K i y))
          (finestComplexAverage L N K i X) c := by
  obtain ⟨j, rfl⟩ : ∃ j, K = i + j := ⟨K - i, by omega⟩
  have key := complexLevelAverage_gaugeTransform_mul_of_near_one hn hL i j hE hs
    (fun l hl ↦ hX l hl.1 hl.2) hg' (by simpa only [Nat.add_sub_cancel_left] using hEr) hsr
  simp only [gaugeTransform_apply]
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (j' : ℕ), j = j' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + j))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + j'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverageDefined (Matrix n n ℂ) L N i j' (cast e X) c ∧
      complexLevelAverageDefined (Matrix n n ℂ) L N i j' (cast e (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X)) c ∧
      complexLevelAverage L N i j' (cast e (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (g' * (Unitary.toUnits ∘ u)) X)) c =
        (g' * (Unitary.toUnits ∘ u)) (levelEmbedN L N (i + j) i c.site) *
          complexLevelAverage L N i j' (cast e X) c *
          ((g' * (Unitary.toUnits ∘ u)) (levelEmbedN L N (i + j) i
            (LatticeLink.target (Pi.single · 1) c)))⁻¹ := by
    rintro j' rfl e
    simp only [cast_eq]
    exact ⟨key.1, key.2.1, by rw [key.2.2, gaugeTransform_apply]⟩
  exact gen (i + j - i) (by omega) _

/-- **The complex comb gauge against the real comb** (L40357–40360: "let `u` be the real comb and
put `g' = g u⁻¹ = e^{iλ}`. Then `|λ| ≤ 54 (M/L) α₁`"): for `x ∈ Z = □^{∼5}`, `|A′| < α₁` on the
bonds meeting `Z` (clause (ii) of the simple bounds) and `13 d (M/L) α₁ ≤ 1/2`,
`g'(x) = g(x) u(x)⁻¹` and its inverse are within `e^{13 d (M/L) α₁} - 1` of `1`, `g` the comb
gauge of `𝐔 = e^{iη_k A′} U` and `u` that of `U` (`d` directions): the comb has fewer than
`d ⌊13 s/2⌋` bonds, `η_k s = M/L`, each bond contributing `e^{iη_k A′(b)}`
(`norm_pathHolonomy_mul_inv_sub_one_le`). -/
theorem norm_octetCombGauge_mul_inv_sub_one_le (D : ConstructionData ι n) [NeZero D.L]
    {oc : List ι} (hoc : oc.Nodup) {N K k : ℕ} [NeZero N] (hk1 : 1 ≤ k) (hk : k ≤ K)
    (hL : 2 ≤ D.L) (hm : 2 ≤ D.m') (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (q : Cubes ι D.L N K D.M (k - 1)) {P : Triple ι n (BareSite ι D.L N K)} {α₁ : ℝ}
    (hα₁ : 0 < α₁) (hsm : 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ ≤ 1 / 2)
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    {x : BareSite ι D.L N K}
    (hx : x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x *
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) x)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ ≤ Real.exp (13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁) - 1 ∧
      ‖(↑(octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x *
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) x)⁻¹)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁) - 1 := by
  classical
  have hM0 : 0 < D.M := pow_pos (NeZero.pos D.L) _
  have hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1) := by
    rw [ConstructionData.M_eq, ← pow_add]
    calc 2 * D.L ^ k ≤ D.L * D.L ^ k := Nat.mul_le_mul_right _ hL
      _ = D.L ^ (k + 1) := (pow_succ' _ _).symm
      _ ≤ D.L ^ (D.m' + (k - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast NeZero.pos D.L
  have hη0 : 0 < levelSpacing D.L k := levelSpacing_pos (NeZero.pos D.L) k
  -- the real field is unitary and each bond of the comb contributes `e^{iη A′(b)}`
  have hV (l : LatticeLink (BareSite ι D.L N K) ι) :
      ‖(((Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 1 ∧
      ‖((((Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 1 := by
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    exact ⟨(CStarRing.norm_coe_unitary _).le, (CStarRing.norm_coe_unitary _).le⟩
  have hstep : ∀ l ∈ pathLinks (Pi.single · 1) (octetCombBase D.L N K D.M k q)
      (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs),
      ‖(((triplePair (levelSpacing D.L k) P).1 l * ((Unitary.toUnits ∘ fun l ↦
        Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ ≤ Real.exp (levelSpacing D.L k * α₁) - 1 ∧
      ‖((((Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l) *
        ((triplePair (levelSpacing D.L k) P).1 l)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          Real.exp (levelSpacing D.L k * α₁) - 1 := by
    intro l hl
    have hAl := hA l (meets_of_mem_pathLinks_octetComb hk hM0 hLs hs hoc q hx hl)
    have hn' : ‖(levelSpacing D.L k : ℂ) • Complex.I •
        ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ ≤ levelSpacing D.L k * α₁ := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη0]
      exact mul_le_mul_of_nonneg_left hAl.le hη0.le
    have he := Real.exp_le_exp.2 hn'
    simp only [triplePair, twistedField, Function.comp_apply, mul_inv_cancel_right,
      mul_inv_rev, mul_inv_cancel_left, coe_expUnit, coe_expUnit_inv]
    exact ⟨(NormedSpace.norm_exp_sub_one_le _).trans (by linarith),
      (NormedSpace.norm_exp_sub_one_le _).trans (by rw [norm_neg]; linarith)⟩
  have hg0 : 0 ≤ Real.exp (levelSpacing D.L k * α₁) - 1 := by
    linarith [Real.one_le_exp (mul_pos hη0 hα₁).le]
  have key := norm_pathHolonomy_mul_inv_sub_one_le hV hg0 (octetCombBase D.L N K D.M k q)
    (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs) hstep
  rw [add_sub_cancel, ← Real.exp_nat_mul] at key
  -- the length of the comb
  have hlen : (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs).length ≤
      Fintype.card ι * (13 * (D.M * D.L ^ (k - 1)) / 2) := by
    refine length_axialWord_le hoc fun ν ↦ ?_
    have h := two_mul_natAbs_valMinAbs_sub_octetCombBase_lt hk hM0 hLs hs q hx ν
    omega
  set s := D.M * D.L ^ (k - 1) with hs_def
  have hηs : levelSpacing D.L k * (s : ℝ) = (D.M : ℝ) / D.L := by
    have hpow : (D.L : ℝ) ^ k = (D.L : ℝ) ^ (k - 1) * D.L := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [levelSpacing, hs_def, Nat.cast_mul, Nat.cast_pow, hpow]
    field_simp
  set w := axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs with hw
  set x₀ := 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ with hx₀d
  have hlen' : (w.length : ℝ) * (levelSpacing D.L k * α₁) ≤ x₀ / 2 := by
    have h3 : ((13 * s / 2 : ℕ) : ℝ) ≤ 13 * (s : ℝ) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := 13 * s) (n := 2)
      push_cast at this
      exact this
    have h1 : (w.length : ℝ) ≤ (Fintype.card ι : ℝ) * (13 * (s : ℝ) / 2) := by
      have h2 : (w.length : ℝ) ≤ ((Fintype.card ι * (13 * s / 2) : ℕ) : ℝ) := by
        exact_mod_cast hlen
      rw [Nat.cast_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    calc (w.length : ℝ) * (levelSpacing D.L k * α₁)
        ≤ (Fintype.card ι : ℝ) * (13 * (s : ℝ) / 2) * (levelSpacing D.L k * α₁) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 13 * Fintype.card ι * (levelSpacing D.L k * (s : ℝ)) * α₁ / 2 := by ring
      _ = x₀ / 2 := by rw [hηs, hx₀d]
  have hx₀ : 0 ≤ x₀ := by positivity
  have h1 : ‖((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x *
      (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
        Matrix.specialUnitaryGroup.toUnitary (P.1 l)) x)⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp (x₀ / 2) - 1 :=
    key.trans (by linarith [Real.exp_le_exp.2 hlen'])
  -- the inverse
  have hy1 : 1 ≤ Real.exp (x₀ / 2) := Real.one_le_exp (by positivity)
  have hy2 : Real.exp (x₀ / 2) ≤ 4 / 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ x₀ / 2 by positivity)
      (show x₀ / 2 < 1 by linarith)
    refine h.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsq : Real.exp x₀ = Real.exp (x₀ / 2) * Real.exp (x₀ / 2) := by
    rw [← Real.exp_add]; ring_nf
  have ht1 : Real.exp (x₀ / 2) - 1 < 1 := by linarith
  have h2 := Units.norm_inv_sub_one_le _ h1 ht1
  have hq : 0 ≤ 1 + Real.exp (x₀ / 2) - Real.exp (x₀ / 2) * Real.exp (x₀ / 2) := by nlinarith
  have hinv : (Real.exp (x₀ / 2) - 1) / (1 - (Real.exp (x₀ / 2) - 1)) ≤ Real.exp x₀ - 1 := by
    rw [div_le_iff₀ (by linarith), hsq]
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) hq]
  refine ⟨h1.trans ?_, h2.trans hinv⟩
  linarith [Real.exp_le_exp.2 (show x₀ / 2 ≤ x₀ by linarith)]

/-- **The field in the real comb gauge** (L40366–40368: "using
`|i⁻¹ log(𝐔^u)| ≤ (3/2)(α₁ + 27 (M/L) α₀) η_n`"): for a bond `b` with both end points in
`Z = □^{∼5}`, `𝐔^u(b)` is special and `|𝐔^u(b) - 1| ≤ e^{η_k (α₁ + 30 (M/L) α₀)} - 1`, `u` the
comb gauge of the real field `U`, under the real curvature bound `|∂U - 1| < α₀ η_k²` on `Z`
(clause (i) of the simple bounds) and `|A′| < α₁` on the bonds meeting `Z` (clause (ii)):
`𝐔^u(b) = (u(b₋) e^{iη_k A′(b)} u(b₋)⁻¹) U^u(b)`, the first factor a unitary conjugate, and
`|U^u(b) - 1| ≤ 30 (M/L) α₀ η_k` (`norm_octetCombField_sub_one_le` at `(U, 0, 0)`). -/
theorem norm_gaugeTransform_octetCombGauge_sub_one_le (D : ConstructionData ι n) [NeZero D.L]
    {oc : List ι} (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N]
    (hd : Fintype.card ι = 3) (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤ 1 / 1000)
    (hcurvU : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2)
      (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)))
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    {l : LatticeLink (BareSite ι D.L N K) ι}
    (hl : l.site ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
    (hl' : l.site + Pi.single l.dir 1 ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)))
        (triplePair (levelSpacing D.L k) P).1 l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 ∧
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)))
        (triplePair (levelSpacing D.L k) P).1 l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        Real.exp (levelSpacing D.L k * (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀)) - 1 := by
  classical
  have hη0 : 0 < levelSpacing D.L k := levelSpacing_pos (NeZero.pos D.L) k
  have hP0 := triplePair_fst_zero (levelSpacing D.L k) P.1 (0 : Form ι n (BareSite ι D.L N K))
  -- the comb bound for the real field
  have hb := norm_octetCombField_sub_one_le D hoc hoc' hd hk1 hk hL hm hs h13 q
    (P := (P.1, 0, 0)) hα₀ hα₁ hsmall (by rw [hP0]; exact hcurvU)
    (fun _ _ ↦ by simpa using hα₁) hl hl'
  rw [hP0] at hb
  -- the split `𝐔^u(b) = (u e u⁻¹) U^u(b)`
  have hsplit : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
        Matrix.specialUnitaryGroup.toUnitary (P.1 l))) (triplePair (levelSpacing D.L k) P).1 l =
      octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l.site *
        expUnit ((levelSpacing D.L k : ℂ) • Complex.I •
          ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) *
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l.site)⁻¹ *
      octetCombField D oc N K k q (Unitary.toUnits ∘ fun l ↦
        Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l := by
    simp only [octetCombField, gaugeTransform_apply, triplePair, twistedField,
      Function.comp_apply]
    group
  -- the comb gauge of the real field is contractive
  have hV (l : LatticeLink (BareSite ι D.L N K) ι) :
      ‖(((Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 1 ∧
      ‖((((Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 1 := by
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    exact ⟨(CStarRing.norm_coe_unitary _).le, (CStarRing.norm_coe_unitary _).le⟩
  have hu := norm_pathHolonomy_units_le (e := (Pi.single · 1)) le_rfl hV
    (octetCombBase D.L N K D.M k q)
    (axialWord oc fun μ ↦ (l.site μ - octetCombBase D.L N K D.M k q μ).valMinAbs)
  rw [one_pow] at hu
  -- the twist
  have hn' : ‖(levelSpacing D.L k : ℂ) • Complex.I •
      ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ ≤ levelSpacing D.L k * α₁ := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη0]
    exact mul_le_mul_of_nonneg_left (hA l (Or.inl hl)).le hη0.le
  have he : ‖((expUnit ((levelSpacing D.L k : ℂ) • Complex.I •
      ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) -
        1‖ ≤ Real.exp (levelSpacing D.L k * α₁) - 1 := by
    rw [coe_expUnit]
    exact (NormedSpace.norm_exp_sub_one_le _).trans (by linarith [Real.exp_le_exp.2 hn'])
  have ha : ‖((octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l.site *
        expUnit ((levelSpacing D.L k : ℂ) • Complex.I •
          ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) *
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l.site)⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp (levelSpacing D.L k * α₁) - 1 := by
    rw [Units.val_mul, Units.val_mul]
    refine (Units.norm_mul_mul_inv_sub_one_le _ _).trans ?_
    have h := mul_le_mul (mul_le_mul hu.1 hu.2 (norm_nonneg _) zero_le_one) he (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 * 1)
    rwa [one_mul, one_mul] at h
  refine ⟨?_, ?_⟩
  · have hdet1 := det_coe_triplePair_fst (levelSpacing D.L k) P
    have hdetU := det_coe_triplePair_fst (levelSpacing D.L k)
      ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
    rw [hP0] at hdetU
    have h1 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘
        (triplePair (levelSpacing D.L k) P).1 = 1 := by
      funext l
      ext
      simp [hdet1 l]
    have hU1 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘
        (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) = 1 := by
      funext l
      ext
      simpa using hdetU l
    have h2 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘
        octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l)) = 1 := by
      funext x
      rw [Function.comp_apply, octetCombGauge, map_pathHolonomy, hU1, pathHolonomy_one,
        Pi.one_apply]
    have h3 := congrFun (map_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ))
      (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
        Matrix.specialUnitaryGroup.toUnitary (P.1 l))) (triplePair (levelSpacing D.L k) P).1) l
    rw [h1, h2, gaugeTransform_one] at h3
    simpa using congrArg Units.val h3
  · rw [hsplit]
    refine (norm_mul_sub_one_le_mul_one_add ha hb).trans ?_
    have h1 := Real.add_one_le_exp (30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k)
    have h2 : Real.exp (levelSpacing D.L k * (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀)) =
        Real.exp (levelSpacing D.L k * α₁) *
          Real.exp (30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := mul_le_mul_of_nonneg_left (show 1 + 30 * ((D.M : ℝ) / D.L) * α₀ *
      levelSpacing D.L k ≤ Real.exp (30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k) by
        linarith) (Real.exp_pos (levelSpacing D.L k * α₁)).le
    have e5 : (1 + (Real.exp (levelSpacing D.L k * α₁) - 1)) *
        (1 + 30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k) - 1 =
        Real.exp (levelSpacing D.L k * α₁) *
          (1 + 30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k) - 1 := by ring
    rw [e5, h2]
    linarith

/-- **The first clause of (eq:octet-comb-datum) at the octet objects** (YM3_main.tex @5d883a6,
L40329–40377: "`M_{𝐁^□_n}(𝐔) = V^v`", `V = M_{𝐁^□_n}(W)`, `W = 𝐔^g`, `v = g⁻¹|_{𝐁^□_n}`; three
directions, `G = SU(2)` (`#n ≤ 3`), `L ≥ 4`, the standing conditions of `norm_octetRow_sub_one_lt`):
for `𝐔 = e^{iη_k A′} U` with `|∂U - 1| < α₀ η_k²` on `Z = □^{∼5}` and `|A′| < α₁` on the bonds
meeting `Z` (clauses (i) and (ii) of the simple bounds), `α₀, α₁ > 0` and `(LM)³ (α₀ + α₁) ≤ a_□`
at `a_□ = min {1/1000, c_plain/34, r_st²/8000}` (the source's "sufficiently small
`a_□ = a_□(L) > 0`", L40330), on every reduced row `b` of the octet tower at depth `k` the complex
average of `𝐔` is defined and `M_{𝐁^□_k}(𝐔)(b) = v(b₋) V(b) v(b₊)⁻¹`, `v = g⁻¹` at the iterated
block centres of `b₋, b₊` (`levelEmbedN`). The proof is the source's (L40357–40373): `g = g' u`
with `u` the real comb, `g' = g u⁻¹` within `e^{13 d (M/L) α₁} - 1` of `1`
(`norm_octetCombGauge_mul_inv_sub_one_le`), `𝐔^u` special and within
`e^{η_k (α₁ + 30 (M/L) α₀)} - 1` of `1` on the bonds of `Z`
(`norm_gaugeTransform_octetCombGauge_sub_one_le`), and averaging covariance under `g' u`
(`finestComplexAverage_gaugeTransform_mul_of_near_one`). -/
theorem finestComplexAverage_octetRow_eq_gaugeTransform (D : ConstructionData ι n) [NeZero D.L]
    {oc : List ι} (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N]
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K)
    (hL : 4 ≤ D.L) (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (min (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34)
        (straighteningRadius (Fintype.card ι) D.L ^ 2 / 8000)))
    (hcurvU : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2)
      (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)))
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    (r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k))) :
    finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k r.1
        (fun l ↦ (triplePair (levelSpacing D.L k) P).1 (castLink _ _ l)) r.2.1 ∧
      finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
          (fun l ↦ (triplePair (levelSpacing D.L k) P).1 (castLink _ _ l)) r.2.1 =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ (octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1
            (castSite ι _ _ (levelEmbedN D.L (towerSize D.L N (K - k)) k r.1 y)))⁻¹)
          (finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
            (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
              (castLink _ _ l))) r.2.1 := by
  classical
  have hL2 : 2 ≤ D.L := by omega
  have hm : 2 ≤ D.m' := by omega
  have hT := towerSize_towerSize_sub (L := D.L) (N := N) hk
  have hR' : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐 := by
    rw [ConstructionData.𝔐_eq, ← pow_add]
    calc 2 * D.L ≤ D.L * D.L := Nat.mul_le_mul_right _ hL2
      _ = D.L ^ 2 := (sq _).symm
      _ ≤ D.L ^ (D.r₁' + D.𝔐') := Nat.pow_le_pow_right (by omega) (by omega)
  have hsep := isSeparatedTower_octetTower D N K k hk hL2 h𝔐 hM hs q
  -- the real constants
  have hsm1 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤ 1 / 1000 := hsmall.trans (min_le_left _ _)
  have hsm3 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      straighteningRadius (Fintype.card ι) D.L ^ 2 / 8000 :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
  have hM1 : (1 : ℝ) ≤ D.M := by exact_mod_cast pow_pos (NeZero.pos D.L) _
  have hLM1 : (1 : ℝ) ≤ ((D.L : ℝ) * D.M) ^ 3 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL1 hM1)
  have hLM : (D.M : ℝ) / D.L ≤ ((D.L : ℝ) * D.M) ^ 3 := by
    have h1 : (D.M : ℝ) / D.L ≤ D.M := div_le_self (by positivity) hL1
    have h3 : (D.M : ℝ) ≤ D.L * D.M := le_mul_of_one_le_left (by positivity) hL1
    have h4 : (D.L : ℝ) * D.M ≤ ((D.L : ℝ) * D.M) ^ 3 := by
      calc (D.L : ℝ) * D.M = ((D.L : ℝ) * D.M) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL1 hM1) (by norm_num)
    exact h1.trans (h3.trans h4)
  have hr0 := straighteningRadius_pos (Fintype.card ι) D.L
  have hr16 : straighteningRadius (Fintype.card ι) D.L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ D.L).1.trans (averageLogRadius_le _ D.L)
  have hx1 : α₁ + 30 * ((D.M : ℝ) / D.L) * α₀ ≤ 30 * (((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁)) := by
    nlinarith [mul_le_mul_of_nonneg_right hLM hα₀.le, mul_le_mul_of_nonneg_right hLM1 hα₁.le]
  have hx2 : 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ ≤
      39 * (((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁)) := by
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_right hLM hα₁.le, mul_le_mul_of_nonneg_right hLM hα₀.le,
      mul_pos (show (0 : ℝ) < D.M / D.L by positivity) hα₀]
  have hE0 : 0 ≤ levelSpacing D.L k * (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀) := by
    have := levelSpacing_pos (NeZero.pos D.L) k
    positivity
  have hs0 : 0 ≤ 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ := by positivity
  have hsm13 : 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ ≤ 1 / 2 := by linarith
  have hEr : (D.L : ℝ) ^ (k - (r.1 : ℕ)) * (levelSpacing D.L k *
      (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀)) ≤ straighteningRadius (Fintype.card ι) D.L ^ 2 / 256 := by
    have hpow : (D.L : ℝ) ^ (k - (r.1 : ℕ)) * levelSpacing D.L k ≤ 1 := by
      rw [levelSpacing, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL1 (Nat.sub_le _ _)
    have h1 : 0 ≤ α₁ + 30 * ((D.M : ℝ) / D.L) * α₀ := by positivity
    calc (D.L : ℝ) ^ (k - (r.1 : ℕ)) * (levelSpacing D.L k *
          (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀))
        = (D.L : ℝ) ^ (k - (r.1 : ℕ)) * levelSpacing D.L k *
          (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀) := by ring
      _ ≤ 1 * (α₁ + 30 * ((D.M : ℝ) / D.L) * α₀) := mul_le_mul_of_nonneg_right hpow h1
      _ ≤ _ := by nlinarith
  have hsr : 8 * (13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁) ≤
      straighteningRadius (Fintype.card ι) D.L := by nlinarith
  -- the sites read on a row lie in `Z`
  have hmem (y : ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) k))
      (hy : towerIndex D.L (towerSize D.L N (K - k)) k r.1 y = r.2.1.site ∨
        towerIndex D.L (towerSize D.L N (K - k)) k r.1 y = r.2.1.site + Pi.single r.2.1.dir 1) :
      castSite ι _ (towerSize D.L N K) y ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)) :=
    (mem_octetTower_zero_iff D N K k q k).1 (mem_of_towerIndex_mem_reducedRows hsep hR' r.2.2 hy)
  -- the real comb `u` as a unitary gauge, and `g' = g u⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : BareSite ι D.L N K → unitary (Matrix n n ℂ),
      Unitary.toUnits ∘ u = octetCombGauge D oc N K k q
        (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) :=
    ⟨fun x ↦ pathHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
      (octetCombBase D.L N K D.M k q)
      (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs),
      funext fun x ↦ map_pathHolonomy _ Unitary.toUnits _ _⟩
  obtain ⟨g', hg'⟩ : ∃ g' : BareSite ι D.L N K → (Matrix n n ℂ)ˣ, g' = fun x ↦
      octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x *
        (Unitary.toUnits (u x))⁻¹ := ⟨_, rfl⟩
  have hX (l : LatticeLink (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) k)) ι) :
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦ u (castSite ι _ _ x))
        (fun l ↦ (triplePair (levelSpacing D.L k) P).1 (castLink _ _ l)) l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (octetCombGauge D oc N K k q (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (P.1 l))) (triplePair (levelSpacing D.L k) P).1
        (castLink _ _ l) := by
    rw [← hu]
    simp only [gaugeTransform_apply, Function.comp_apply, LatticeLink.target, castLink,
      castSite_add_single_of_eq hT]
  have hG (x : ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) k)) :
      (((fun x ↦ g' (castSite ι _ (towerSize D.L N K) x)) *
        (Unitary.toUnits ∘ fun x ↦ u (castSite ι _ (towerSize D.L N K) x)) :
          (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) k)) → (Matrix n n ℂ)ˣ) x) =
        octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1
          (castSite ι _ (towerSize D.L N K) x) := by
    simp only [Pi.mul_apply, Function.comp_apply, hg', inv_mul_cancel_right]
  have hW : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      ((fun x ↦ g' (castSite ι _ (towerSize D.L N K) x)) *
        (Unitary.toUnits ∘ fun x ↦ u (castSite ι _ (towerSize D.L N K) x)) :
          (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) k)) → (Matrix n n ℂ)ˣ)
      (fun l ↦ (triplePair (levelSpacing D.L k) P).1 (castLink _ _ l)) =
      fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1
        (castLink _ _ l) := by
    funext l
    simp only [gaugeTransform_apply, hG, octetCombField, LatticeLink.target, castLink,
      castSite_add_single_of_eq hT]
  -- averaging covariance under `g' u` on the row
  obtain ⟨hdef, -, hcov⟩ := finestComplexAverage_gaugeTransform_mul_of_near_one hn hL2
    (K := k) (i := (r.1 : ℕ)) (Nat.le_of_lt_succ r.1.2)
    (X := fun l ↦ (triplePair (levelSpacing D.L k) P).1 (castLink _ _ l))
    (u := fun x ↦ u (castSite ι _ _ x)) (g' := fun x ↦ g' (castSite ι _ _ x)) (c := r.2.1)
    hE0 hs0 (fun l h₁ h₂ ↦ by
      rw [hX l]
      have hx₂ := hmem _ h₂
      rw [castSite_add_single_of_eq hT] at hx₂
      exact norm_gaugeTransform_octetCombGauge_sub_one_le D hoc hoc' hd hk1 hk hL2 hm hs h13 q
        hα₀ hα₁ hsm1 hcurvU hA (hmem _ h₁) hx₂)
    (fun y hy ↦ by
      have h := norm_octetCombGauge_mul_inv_sub_one_le D hoc hk1 hk hL2 hm hs q hα₁ hsm13 hA
        (hmem y hy)
      rw [← congrFun hu (castSite ι _ _ y)] at h
      simpa only [hg', Function.comp_apply] using h) hEr hsr
  rw [hW] at hcov
  refine ⟨hdef, ?_⟩
  rw [gaugeTransform_apply, hcov, gaugeTransform_apply]
  simp only [hG]
  group

/-- **(eq:octet-comb-datum) at the octet objects** (YM3_main.tex @5d883a6, L40329–40340, verified
L40343–40377): for `P = (U, A′)` in the window domain on `Z = □^{∼5}` with radii `(α₀, α₁)`
(`octetWindowDomain`), three directions, `G = SU(2)` (`#n ≤ 3`), `L ≥ 4`, the standing conditions
of `norm_octetRow_sub_one_lt`, `α₀, α₁ > 0` and `(LM)³ (α₀ + α₁) ≤ a_□` at
`a_□ = min {1/1000, c_plain/34, r_st²/8000}`, with `g(x) = 𝐔(Γ_{y₀,x})`, `W = 𝐔^g`,
`V = M_{𝐁^□_k}(W)` and `v = g⁻¹`: on every reduced row `b` of the octet tower at depth `k`,
`M_{𝐁^□_k}(𝐔)(b) = V^v(b)` and `|V(b) - I| < K_□ M α₀`; at every bare site `x` of `Z`,
`|v(x)| |v(x)⁻¹| < e^{K_□ M α₁}`; and `v(y₀) = I`, `K_□ = 5 C_Q`
(`finestComplexAverage_octetRow_eq_gaugeTransform`, `norm_octetRow_sub_one_lt`,
`norm_inv_mul_norm_octetCombGauge_lt`, `octetCombGauge_octetCombBase`). -/
theorem octetCombDatum_of_mem_octetWindowDomain (D : ConstructionData ι n) [NeZero D.L]
    {oc : List ι} (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {aorb : ℝ} {N K k : ℕ} [NeZero N]
    {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i}
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hk1 : 1 ≤ k) (hk : k ≤ K)
    (hL : 4 ≤ D.L) (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (min (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34)
        (straighteningRadius (Fintype.card ι) D.L ^ 2 / 8000)))
    {P : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)}
    (hP : P ∈ octetWindowDomain D oc aorb N K A k q α₀ α₁) :
    (∀ r : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k (octetTower D N K k q k)),
      finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k r.1
          (fun l ↦ (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1 (castLink _ _ l)) r.2.1 ∧
        finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
            (fun l ↦ (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1 (castLink _ _ l)) r.2.1 =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun y ↦ (octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k)
              (P.1, P.2, 0)).1 (castSite ι _ _ (levelEmbedN D.L (towerSize D.L N (K - k)) k r.1
                y)))⁻¹)
            (finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
              (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k)
                (P.1, P.2, 0)).1 (castLink _ _ l))) r.2.1 ∧
        ‖((finestComplexAverage D.L (towerSize D.L N (K - k)) k r.1
          (fun l ↦ octetCombField D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1
            (castLink _ _ l)) r.2.1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
          5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₀) ∧
    (∀ x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)),
      ‖(((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1 x)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ *
        ‖((((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1
          x)⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ <
        Real.exp (5 * plainAverageConstant (Fintype.card ι) D.L * D.M * α₁)) ∧
    (octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1
      (octetCombBase D.L N K D.M k q))⁻¹ = 1 := by
  have hsmall2 : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤
      min (1 / 1000) (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34) :=
    hsmall.trans (min_le_min le_rfl (min_le_left _ _))
  refine ⟨fun r ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := finestComplexAverage_octetRow_eq_gaugeTransform D hoc hoc' hd hn hk1 hk hL
      hR h𝔐 hM hs h13 q (P := (P.1, P.2, 0)) hα₀ hα₁ hsmall hP.1 (fun l hl ↦ hP.2.2.1.1 l hl) r
    exact ⟨h1, h2, (norm_octetRow_sub_one_lt_of_mem_octetWindowDomain D hoc hoc' hd hn hk1 hk hL
      hR h𝔐 hM hs h13 q hα₀ hα₁ hsmall2 hP r).2⟩
  · exact norm_inv_mul_norm_octetCombGauge_lt D hoc hd hk1 hk (by omega) (by omega) hs q
      (P := (P.1, P.2, 0)) hα₁ (eight_le_plainAverageConstant _ _) (fun l hl ↦ hP.2.2.1.1 l hl) hx
  · rw [octetCombGauge_octetCombBase, inv_one]

omit [Nonempty n] in
/-- **Witness of the hypotheses of `finestComplexAverage_octetRow_eq_gaugeTransform`**:
`a_□ = min {1/1000, c_plain/34, r_st²/8000}` is positive, and the vacuum triple `(1, 0, 0)` has
real curvature below `α₀ η_k²` on `Z = □^{∼5}` for every `α₀ > 0` (its potential bound and the
standing conditions as in `octetRow_hypotheses_vacuum`). -/
theorem octetRowCovariance_hypotheses_vacuum (D : ConstructionData ι n) [NeZero D.L] {N K k : ℕ}
    (q : Cubes ι D.L N K D.M (k - 1)) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    0 < min (1 / 1000 : ℝ) (min (plainAveragePerturbationRadius (Fintype.card ι) D.L / 34)
      (straighteningRadius (Fintype.card ι) D.L ^ 2 / 8000)) ∧
      PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
        (α₀ * levelSpacing D.L k ^ 2) (Unitary.toUnits ∘ fun l ↦
          Matrix.specialUnitaryGroup.toUnitary (((1, 0, 0) : Triple ι n (BareSite ι D.L N K)).1 l))
        := by
  refine ⟨lt_min (by norm_num) (lt_min
    (div_pos (plainAveragePerturbationRadius_pos _ _) (by norm_num))
    (div_pos (pow_pos (straighteningRadius_pos _ _) 2) (by norm_num))), fun p _ ↦ ?_⟩
  have hc : 0 < α₀ * levelSpacing D.L k ^ 2 :=
    mul_pos hα₀ (pow_pos (levelSpacing_pos (NeZero.pos D.L) k) 2)
  simpa [plaquetteHolonomy, squareHolonomy] using hc

end LatticeGauge.LargeField
