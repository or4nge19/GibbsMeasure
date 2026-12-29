/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.IslandTree
public import GibbsMeasure.Model.LatticeGauge.LargeField.WilsonAbsorption
public import GibbsMeasure.Model.LatticeGauge.WordHomotopy

/-!
# The supported fillings of the shell tree of a box annulus

Codex rs73 §§2–3, rs78 §§5–6. The four-dimensional box `E = [a, b]` with a nonempty hole
`H = [a′, b′]` strictly inside it (`a < a′ ≤ b′ < b`) carries the shell tree of
`annulusWord [3, 2] 0 1`: from the corner `a`, the tail along `3`, `2`, then `1` and `0`, with the
detour through the far face beyond a threshold `a′₀ - 1 ≤ c ≤ b′₀` (its vertices stay in `E ∖ H`,
`pathEnd_take_annulusWord_mem`).

* `BoxShell.annulusWord_eq`, `BoxShell.exists_annulusWord_eq`: the contours written out; their
  planar part depends on the first two coordinates only. `BoxShell.length_annulusWord_le`: at most
  `5 D` steps, `D` a bound of the side lengths `b_i - a_i`.
* The link classes (rs73 §§3.2–3.4): tail links (`BoxShell.exists_wordHomotopy_loop_three`,
  `BoxShell.exists_wordHomotopy_loop_two`: sweep the contour across the step, `≤ 4 D`);
  second-axis links (`BoxShell.exists_wordHomotopy_loop_one`: one strip, `≤ D`); first-axis links
  (`BoxShell.exists_wordHomotopy_loop_zero`: free cancellation off the threshold; at the crossing
  the rectangle `[a₀, b₀] × [a₁, x₁]` conjugated by the tail,
  `BoxShell.exists_wordHomotopy_rectangle`: the rectangle itself if it misses the hole, otherwise
  bands to the nearer exit of the hole along `2` and a cap, `≤ D² + 2 D² = 3 D²`).
* **`exists_wordHomotopy_annulusWord_loop`**: every link of `E ∖ H` has a contraction of its
  fundamental loop with at most `3 D²` exchanges, all faces in `E ∖ H`;
  `exists_wordHomotopy_stem_annulusWord_loop`: a common stem from an exterior root changes neither.
* `norm_sub_one_le_of_annulusWord`: the axial-gauge bound `3 D² ε + (10 D + 1) η` (rs78 (12)).
* `norm_argSelfAdjoint_lt_of_annulusWord`: the filling fed to the rs76 absorption
  (`WilsonAbsorption`): the threshold of CMP 122 (1989) 355, p. 382, local extraction line 807
  (file in `WilsonAbsorption`), with its `24`.

**Scope.** ACTUAL NESTED BOXES only: a reduction, NOT the source statement. The source's last
annulus (local extraction lines 779–787) is a shell of nested boxes at the generating scale only for
box components (rs78 §5); the hull preparation changes the terminal exclusion (rs78 §1) and a
non-box component can carry an essential period that no supported filling contracts (Codex rs79;
Divergences RS44-FILLING, CMP122-PERIOD, research rs82/rs83). The bound `D ≤ C R^{1+β₀}` of the
bond diameter and the background remainder are explicit inputs of the last theorem.
-/

@[expose] public section

namespace LatticeGauge

namespace BoxShell

/-! ### The contours of the four-dimensional shell tree -/

/-- **The contour of the shell tree** in dimension four (`annulusWord` with the tail directions
`3, 2`, then `1`, `0`), written out: the tail `3^{x₃} 2^{x₂}` (offsets from `a`), then
`1^{x₁} 0^{x₀}` if `x₀ ≤ c`, and otherwise `0^{D₀} 1^{x₁} 0^{-(b₀ - x₀)}` (Codex rs73 (2.1),
unreduced). -/
theorem annulusWord_eq {a b x : Fin 4 → ℤ} (c : ℤ) (hx : a ≤ x) :
    annulusWord [3, 2] 0 1 a b c x = List.replicate (x 3 - a 3).toNat (3, true) ++
      List.replicate (x 2 - a 2).toNat (2, true) ++
        (if x 0 ≤ c then List.replicate (x 1 - a 1).toNat (1, true) ++
          List.replicate (x 0 - a 0).toNat (0, true)
        else List.replicate (b 0 - a 0).toNat (0, true) ++
          List.replicate (x 1 - a 1).toNat (1, true) ++
            List.replicate (b 0 - x 0).toNat (0, false)) := by
  have h0 : a 0 ≤ x 0 := hx 0
  have h1 : a 1 ≤ x 1 := hx 1
  have h2 : a 2 ≤ x 2 := hx 2
  have h3 : a 3 ≤ x 3 := hx 3
  have e0 : (x 0 - a 0).natAbs = (x 0 - a 0).toNat := by omega
  have e1 : (x 1 - a 1).natAbs = (x 1 - a 1).toNat := by omega
  have e2 : (x 2 - a 2).natAbs = (x 2 - a 2).toNat := by omega
  have e3 : (x 3 - a 3).natAbs = (x 3 - a 3).toNat := by omega
  unfold annulusWord
  split_ifs <;> simp [axialWord, e0, e1, e2, e3, h0, h1, h2, h3]

/-- The steps of the planar part of a contour are along `0` or `1`. -/
theorem fst_eq_zero_or_one_of_mem {p : Prop} [Decidable p] {k l m n o : ℕ} {s : Fin 4 × Bool}
    (hs : s ∈ if p then List.replicate k ((1 : Fin 4), true) ++ List.replicate l ((0 : Fin 4), true)
      else List.replicate m ((0 : Fin 4), true) ++ List.replicate n ((1 : Fin 4), true) ++
        List.replicate o ((0 : Fin 4), false)) : s.1 = 0 ∨ s.1 = 1 := by
  split_ifs at hs
  · simp only [List.mem_append, List.mem_replicate] at hs
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · simp only [List.mem_append, List.mem_replicate] at hs
    rcases hs with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> simp

/-- The integer box in dimension four, coordinate by coordinate. -/
theorem mem_integerBox_iff {a b x : Fin 4 → ℤ} :
    x ∈ integerBox a b ↔ (a 0 ≤ x 0 ∧ x 0 ≤ b 0) ∧ (a 1 ≤ x 1 ∧ x 1 ≤ b 1) ∧
      (a 2 ≤ x 2 ∧ x 2 ≤ b 2) ∧ (a 3 ≤ x 3 ∧ x 3 ≤ b 3) := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

/-- The planar part of a contour has at most `3 D` steps. -/
theorem length_ite_le {a b x : Fin 4 → ℤ} {c : ℤ} (hx : x ∈ integerBox a b) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) :
    (if x 0 ≤ c then List.replicate (x 1 - a 1).toNat ((1 : Fin 4), true) ++
        List.replicate (x 0 - a 0).toNat ((0 : Fin 4), true)
      else List.replicate (b 0 - a 0).toNat ((0 : Fin 4), true) ++
        List.replicate (x 1 - a 1).toNat ((1 : Fin 4), true) ++
          List.replicate (b 0 - x 0).toNat ((0 : Fin 4), false)).length ≤ 3 * D := by
  have h0 := hx 0
  have h1 := hx 1
  have d0 := hD 0
  have d1 := hD 1
  split_ifs <;> simp only [List.length_append, List.length_replicate] <;> omega

/-- **A contour has at most `5 D` steps** (Codex rs78 (12)). -/
theorem length_annulusWord_le {a b x : Fin 4 → ℤ} (c : ℤ) (hx : x ∈ integerBox a b) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) : (annulusWord [3, 2] 0 1 a b c x).length ≤ 5 * D := by
  rw [annulusWord_eq c fun i ↦ (hx i).1]
  have h := length_ite_le (c := c) hx hD
  have h2 := hx 2
  have h3 := hx 3
  have d2 := hD 2
  have d3 := hD 3
  simp only [List.length_append, List.length_replicate] at h ⊢
  omega

/-- The vertices of the boundary word of the rectangle `[a₀, b₀] × [a₁, a₁ + n]` from a site `z`
over its corner avoid the hole when the rectangle surrounds it in the plane: `a₀ < a′₀`,
`b′₀ < b₀`, `a₁ < a′₁`, `b′₁ < a₁ + n` (Codex rs73 §3.2, the side faces). -/
theorem pathEnd_take_rectangle_mem {a b a' b' z : Fin 4 → ℤ} (h0 : a 0 < a' 0)
    (h0' : b' 0 < b 0) (h00 : a 0 ≤ b 0) (h1 : a 1 < a' 1) (hz0 : z 0 = a 0) (hz1 : z 1 = a 1)
    (hz2 : a 2 ≤ z 2 ∧ z 2 ≤ b 2) (hz3 : a 3 ≤ z 3 ∧ z 3 ≤ b 3) {n : ℕ} (hn : a 1 + n ≤ b 1)
    (hn' : b' 1 < a 1 + n) :
    ∀ i ≤ 2 * n + 2 * (b 0 - a 0).toNat, pathEnd (Pi.single · 1) z
      ((List.replicate n ((1 : Fin 4), true) ++ List.replicate (b 0 - a 0).toNat (0, true) ++
        List.replicate n (1, false) ++ List.replicate (b 0 - a 0).toNat (0, false)).take i) ∈
      integerBox a b \ integerBox a' b' := by
  intro i hi
  have hlen : i ≤ (List.replicate n ((1 : Fin 4), true) ++ List.replicate (b 0 - a 0).toNat
      (0, true) ++ List.replicate n (1, false) ++
        List.replicate (b 0 - a 0).toNat (0, false)).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _
    (pathEnd_take_append_mem _ ?_ ?_) ?_) ?_ i hlen
  all_goals
    intro k hk
    simp only [List.length_replicate] at hk
    simp only [pathEnd_append, List.take_replicate, pathEnd_replicate, pathEnd_replicate_false]
    rw [Set.mem_sdiff, mem_integerBox_iff, mem_integerBox_iff]
    simp
    omega

/-- The filling arithmetic (Codex rs73 (3.5)): `ρ (2n + 2m) + n m ≤ 3 D²` for `2ρ, n, m ≤ D`. -/
theorem area_le {ρ n m D : ℕ} (hρ : 2 * ρ ≤ D) (hn : n ≤ D) (hm : m ≤ D) :
    ρ * (2 * n + 2 * m) + n * m ≤ 3 * D ^ 2 := by
  nlinarith [Nat.mul_le_mul hρ (Nat.add_le_add hn hm), Nat.mul_le_mul hn hm]

/-- **The threshold-crossing filling** (Codex rs73 §3.2): the boundary word of the rectangle
`[a₀, b₀] × [a₁, a₁ + n]` over the site `y` (`y₀ = a₀`, `y₁ = a₁`) of the shell `[a, b] ∖ [a′, b′]`
contracts through at most `3 D²` exchanges with every face in the shell, provided the rectangle
does not straddle the hole along `1` (`a₁ + n < a′₁` or `b′₁ < a₁ + n`) or misses it
transversally. If it misses the hole, by the rectangle itself (`n D₀` faces); otherwise by
sweeping its boundary along `2` to the nearer transverse exit of the hole, `ρ ≤ D/2` layers, and
capping it there (`ρ (2n + 2D₀) + n D₀ ≤ 3 D²` faces). -/
theorem exists_wordHomotopy_rectangle {a b a' b' : Fin 4 → ℤ} (ha : ∀ i, a i < a' i)
    (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i) {D : ℕ} (hD : ∀ i, b i - a i ≤ D)
    {y : Fin 4 → ℤ} (hy0 : y 0 = a 0) (hy1 : y 1 = a 1) (hy2 : a 2 ≤ y 2 ∧ y 2 ≤ b 2)
    (hy3 : a 3 ≤ y 3 ∧ y 3 ≤ b 3) {n : ℕ} (hn : a 1 + n ≤ b 1)
    (hfree : a 1 + n < a' 1 ∨ y 2 < a' 2 ∨ b' 2 < y 2 ∨ y 3 < a' 3 ∨ b' 3 < y 3 ∨
      b' 1 < a 1 + n) :
    ∃ H : WordHomotopy (List.replicate n ((1 : Fin 4), true) ++
        List.replicate (b 0 - a 0).toNat (0, true) ++ List.replicate n (1, false) ++
          List.replicate (b 0 - a 0).toNat (0, false)) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) y,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hab0 := hab 0
  have hb0 := hb 0
  have hb2 := hb 2
  have hD0 : (b 0 - a 0).toNat ≤ D := by have := hD 0; omega
  have hnD : n ≤ D := by have := hD 1; omega
  have h00 : a 0 ≤ b 0 := by omega
  by_cases hplain : a 1 + n < a' 1 ∨ y 2 < a' 2 ∨ b' 2 < y 2 ∨ y 3 < a' 3 ∨ b' 3 < y 3
  · refine ⟨WordHomotopy.rectangle ((1 : Fin 4), true) (0, true) (by decide) n
      (b 0 - a 0).toNat, ?_, fun f hf ↦ ?_⟩
    · rw [WordHomotopy.area_rectangle]
      nlinarith [Nat.mul_le_mul hnD hD0]
    · refine corners_mem_of_mem_faces_rectangle _ _ _ _ _ _ _ (fun α hα β hβ ↦ ?_) hf
      simp only [pathEnd_append, pathEnd_replicate]
      rw [Set.mem_sdiff, mem_integerBox_iff, mem_integerBox_iff]
      simp
      omega
  · have hn' : b' 1 < a 1 + n := by omega
    have hab2 : b' 2 - a' 2 + 2 ≤ b 2 - a 2 := by omega
    have hD2 := hD 2
    by_cases hdown : y 2 - a' 2 + 1 ≤ b' 2 + 1 - y 2
    · have hband : ∀ k ≤ (y 2 - a' 2 + 1).toNat, ∀ i ≤ 2 * n + 2 * (b 0 - a 0).toNat,
          pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y (List.replicate k ((2 : Fin 4),
            false))) ((List.replicate n ((1 : Fin 4), true) ++
              List.replicate (b 0 - a 0).toNat (0, true) ++ List.replicate n (1, false) ++
                List.replicate (b 0 - a 0).toNat (0, false)).take i) ∈
            integerBox a b \ integerBox a' b' := by
        intro k hk i hi
        rw [pathEnd_replicate_false]
        exact pathEnd_take_rectangle_mem (ha 0) (hb 0) h00 (ha 1) (by simp [hy0])
          (by simp [hy1]) (by simp; omega) (by simp; omega) hn hn' i hi
      have hcap : ∀ α ≤ n, ∀ β ≤ (b 0 - a 0).toNat, pathEnd (Pi.single · 1)
          (pathEnd (Pi.single · 1) y (List.replicate (y 2 - a' 2 + 1).toNat ((2 : Fin 4), false)))
            (List.replicate β ((0 : Fin 4), true) ++ List.replicate α ((1 : Fin 4), true)) ∈
          integerBox a b \ integerBox a' b' := by
        intro α hα β hβ
        simp only [pathEnd_append, pathEnd_replicate, pathEnd_replicate_false]
        rw [Set.mem_sdiff, mem_integerBox_iff, mem_integerBox_iff]
        simp
        omega
      obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_rectangle_replicate (Pi.single · 1) y
        ((1 : Fin 4), true) (0, true) (2, false) (by decide) (by decide) (by decide) n
        (b 0 - a 0).toNat _ hband hcap
      exact ⟨H, hA ▸ area_le (by omega) hnD hD0, hF⟩
    · have hband : ∀ k ≤ (b' 2 + 1 - y 2).toNat, ∀ i ≤ 2 * n + 2 * (b 0 - a 0).toNat,
          pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y (List.replicate k ((2 : Fin 4),
            true))) ((List.replicate n ((1 : Fin 4), true) ++
              List.replicate (b 0 - a 0).toNat (0, true) ++ List.replicate n (1, false) ++
                List.replicate (b 0 - a 0).toNat (0, false)).take i) ∈
            integerBox a b \ integerBox a' b' := by
        intro k hk i hi
        rw [pathEnd_replicate]
        exact pathEnd_take_rectangle_mem (ha 0) (hb 0) h00 (ha 1) (by simp [hy0])
          (by simp [hy1]) (by simp; omega) (by simp; omega) hn hn' i hi
      have hcap : ∀ α ≤ n, ∀ β ≤ (b 0 - a 0).toNat, pathEnd (Pi.single · 1)
          (pathEnd (Pi.single · 1) y (List.replicate (b' 2 + 1 - y 2).toNat ((2 : Fin 4), true)))
            (List.replicate β ((0 : Fin 4), true) ++ List.replicate α ((1 : Fin 4), true)) ∈
          integerBox a b \ integerBox a' b' := by
        intro α hα β hβ
        simp only [pathEnd_append, pathEnd_replicate]
        rw [Set.mem_sdiff, mem_integerBox_iff, mem_integerBox_iff]
        simp
        omega
      obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_rectangle_replicate (Pi.single · 1) y
        ((1 : Fin 4), true) (0, true) (2, true) (by decide) (by decide) (by decide) n
        (b 0 - a 0).toNat _ hband hcap
      exact ⟨H, hA ▸ area_le (by omega) hnD hD0, hF⟩

/-- **The planar part of a contour** depends on the first two coordinates only: a contour is the
tail `3^{z₃} 2^{z₂}` followed by a word `P` of at most `3 D` steps along `0` and `1`, the same
for all sites `z` with the coordinates `z₀ = x₀`, `z₁ = x₁`. -/
theorem exists_annulusWord_eq {a b x : Fin 4 → ℤ} (c : ℤ) (hx : x ∈ integerBox a b) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) :
    ∃ P : List (Fin 4 × Bool), (∀ s ∈ P, s.1 = 0 ∨ s.1 = 1) ∧ P.length ≤ 3 * D ∧
      ∀ z : Fin 4 → ℤ, a ≤ z → z 0 = x 0 → z 1 = x 1 → annulusWord [3, 2] 0 1 a b c z =
        List.replicate (z 3 - a 3).toNat (3, true) ++
          List.replicate (z 2 - a 2).toNat (2, true) ++ P :=
  ⟨if x 0 ≤ c then List.replicate (x 1 - a 1).toNat ((1 : Fin 4), true) ++
      List.replicate (x 0 - a 0).toNat ((0 : Fin 4), true)
    else List.replicate (b 0 - a 0).toNat ((0 : Fin 4), true) ++
      List.replicate (x 1 - a 1).toNat ((1 : Fin 4), true) ++
        List.replicate (b 0 - x 0).toNat ((0 : Fin 4), false),
    fun _ hs ↦ fst_eq_zero_or_one_of_mem hs, length_ite_le hx hD, fun z hz h0 h1 ↦ by
      rw [annulusWord_eq c hz, h0, h1]⟩

/-- **The tail links along `3`** (Codex rs73 §3.4): at most `4 D ≤ 3 D²` exchanges. -/
theorem exists_wordHomotopy_loop_three {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i)
    (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0)
    {D : ℕ} (hD : ∀ i, b i - a i ≤ D) {x : Fin 4 → ℤ}
    (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single 3 1 ∈ integerBox a b \ integerBox a' b') :
    ∃ H : WordHomotopy (annulusWord [3, 2] 0 1 a b c x ++ (3, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single 3 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have hvx := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hx.1 hx.2
  have hvz := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hz.1 hz.2
  have z0 : (x + Pi.single 3 1 : Fin 4 → ℤ) 0 = x 0 := by simp
  have z1 : (x + Pi.single 3 1 : Fin 4 → ℤ) 1 = x 1 := by simp
  have z2 : (x + Pi.single 3 1 : Fin 4 → ℤ) 2 = x 2 := by simp
  have z3 : (x + Pi.single 3 1 : Fin 4 → ℤ) 3 = x 3 + 1 := by simp
  have h3 : a 3 ≤ x 3 := (hx.1 3).1
  have h2 : x 2 ≤ b 2 := (hx.1 2).2
  have d2 := hD 2
  have e3 : (x 3 + 1 - a 3).toNat = (x 3 - a 3).toNat + 1 := by omega
  obtain ⟨P, hPdir, hPlen, hP⟩ := exists_annulusWord_eq c hx.1 hD
  obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_loop_of_eq_replicate (Pi.single · 1) a (3, true)
    (Q := []) (n := (x 3 - a 3).toNat) (B := List.replicate (x 2 - a 2).toNat (2, true) ++ P)
    (by rw [hP x (fun i ↦ (hx.1 i).1) rfl rfl]; simp)
    (by rw [hP _ (fun i ↦ (hz.1 i).1) z0 z1, z2, z3, e3]; simp)
    (fun s hs ↦ by
      rcases List.mem_append.1 hs with hs | hs
      · rw [(List.mem_replicate.1 hs).2]
        decide
      · rcases hPdir s hs with h | h <;> rw [h] <;> decide) hvx hvz
  have hD2 : 2 ≤ D := by
    have := ha 0
    have := hab 0
    have := hb 0
    have := hD 0
    omega
  refine ⟨H, hA.trans ?_, hF⟩
  simp only [List.length_append, List.length_replicate]
  nlinarith [show (x 2 - a 2).toNat ≤ D by omega]

/-- **The tail links along `2`** (Codex rs73 §3.4): at most `3 D` exchanges. -/
theorem exists_wordHomotopy_loop_two {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i)
    (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) {x : Fin 4 → ℤ} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single 2 1 ∈ integerBox a b \ integerBox a' b') :
    ∃ H : WordHomotopy (annulusWord [3, 2] 0 1 a b c x ++ (2, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single 2 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have hvx := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hx.1 hx.2
  have hvz := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hz.1 hz.2
  have z0 : (x + Pi.single 2 1 : Fin 4 → ℤ) 0 = x 0 := by simp
  have z1 : (x + Pi.single 2 1 : Fin 4 → ℤ) 1 = x 1 := by simp
  have z2 : (x + Pi.single 2 1 : Fin 4 → ℤ) 2 = x 2 + 1 := by simp
  have z3 : (x + Pi.single 2 1 : Fin 4 → ℤ) 3 = x 3 := by simp
  have h2 : a 2 ≤ x 2 := (hx.1 2).1
  have e2 : (x 2 + 1 - a 2).toNat = (x 2 - a 2).toNat + 1 := by omega
  obtain ⟨P, hPdir, hPlen, hP⟩ := exists_annulusWord_eq c hx.1 hD
  obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_loop_of_eq_replicate (Pi.single · 1) a (2, true)
    (Q := List.replicate (x 3 - a 3).toNat (3, true)) (n := (x 2 - a 2).toNat) (B := P)
    (hP x (fun i ↦ (hx.1 i).1) rfl rfl)
    (by rw [hP _ (fun i ↦ (hz.1 i).1) z0 z1, z2, z3, e2])
    (fun s hs ↦ by rcases hPdir s hs with h | h <;> rw [h] <;> decide) hvx hvz
  refine ⟨H, hA.trans (hPlen.trans ?_), hF⟩
  have := Nat.le_self_pow (n := 2) (by norm_num) D
  omega

/-- **The links along the second axis** (Codex rs73 §3.3): at most `D` exchanges, the strip
between the first coordinates `a₀` and `x₀` (if `x₀ ≤ c`) or `x₀` and `b₀` (otherwise). -/
theorem exists_wordHomotopy_loop_one {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i)
    (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) {x : Fin 4 → ℤ} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single 1 1 ∈ integerBox a b \ integerBox a' b') :
    ∃ H : WordHomotopy (annulusWord [3, 2] 0 1 a b c x ++ (1, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single 1 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have hvx := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hx.1 hx.2
  have hvz := pathEnd_take_annulusWord_mem (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide)
    (by decide) (ha 0) (ha 1) (hb 0) hc₁ hc₂ hz.1 hz.2
  have z0 : (x + Pi.single 1 1 : Fin 4 → ℤ) 0 = x 0 := by simp
  have z1 : (x + Pi.single 1 1 : Fin 4 → ℤ) 1 = x 1 + 1 := by simp
  have z2 : (x + Pi.single 1 1 : Fin 4 → ℤ) 2 = x 2 := by simp
  have z3 : (x + Pi.single 1 1 : Fin 4 → ℤ) 3 = x 3 := by simp
  have hxa : a ≤ x := fun i ↦ (hx.1 i).1
  have hza : a ≤ x + Pi.single 1 1 := fun i ↦ (hz.1 i).1
  have h0 := hx.1 0
  have h1 := hx.1 1
  have d0 := hD 0
  have hDD := Nat.le_self_pow (n := 2) (by norm_num) D
  have e1 : (x 1 + 1 - a 1).toNat = (x 1 - a 1).toNat + 1 := by omega
  by_cases hc : x 0 ≤ c
  · obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_loop_of_eq_replicate (Pi.single · 1) a (1, true)
      (Q := List.replicate (x 3 - a 3).toNat (3, true) ++
        List.replicate (x 2 - a 2).toNat (2, true)) (n := (x 1 - a 1).toNat)
      (B := List.replicate (x 0 - a 0).toNat (0, true))
      (by rw [annulusWord_eq c hxa, ite_eq_left hc]; simp)
      (by rw [annulusWord_eq c hza, z0, z1, z2, z3, e1, ite_eq_left hc]; simp)
      (fun s hs ↦ by rw [(List.mem_replicate.1 hs).2]; decide) hvx hvz
    refine ⟨H, hA.trans ?_, hF⟩
    simp only [List.length_replicate]
    omega
  · obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_loop_of_eq_replicate (Pi.single · 1) a (1, true)
      (Q := List.replicate (x 3 - a 3).toNat (3, true) ++
        List.replicate (x 2 - a 2).toNat (2, true) ++ List.replicate (b 0 - a 0).toNat (0, true))
      (n := (x 1 - a 1).toNat) (B := List.replicate (b 0 - x 0).toNat (0, false))
      (by rw [annulusWord_eq c hxa, ite_eq_right hc]; simp)
      (by rw [annulusWord_eq c hza, z0, z1, z2, z3, e1, ite_eq_right hc]; simp)
      (fun s hs ↦ by rw [(List.mem_replicate.1 hs).2]; decide) hvx hvz
    refine ⟨H, hA.trans ?_, hF⟩
    simp only [List.length_replicate]
    omega

/-- **The links along the first axis** (Codex rs73 §3.2): away from the threshold `c` the loop
cancels freely; at the crossing `x₀ = c` it is the boundary of the rectangle
`[a₀, b₀] × [a₁, x₁]` conjugated by the tail, filled by `exists_wordHomotopy_rectangle`
(at most `3 D²` exchanges). -/
theorem exists_wordHomotopy_loop_zero {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i)
    (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0)
    {D : ℕ} (hD : ∀ i, b i - a i ≤ D) {x : Fin 4 → ℤ}
    (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single 0 1 ∈ integerBox a b \ integerBox a' b') :
    ∃ H : WordHomotopy (annulusWord [3, 2] 0 1 a b c x ++ (0, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single 0 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have z0 : (x + Pi.single 0 1 : Fin 4 → ℤ) 0 = x 0 + 1 := by simp
  have z1 : (x + Pi.single 0 1 : Fin 4 → ℤ) 1 = x 1 := by simp
  have z2 : (x + Pi.single 0 1 : Fin 4 → ℤ) 2 = x 2 := by simp
  have z3 : (x + Pi.single 0 1 : Fin 4 → ℤ) 3 = x 3 := by simp
  have hxa : a ≤ x := fun i ↦ (hx.1 i).1
  have hza : a ≤ x + Pi.single 0 1 := fun i ↦ (hz.1 i).1
  have h0 : a 0 ≤ x 0 := (hx.1 0).1
  have hz0 : x 0 + 1 ≤ b 0 := z0 ▸ (hz.1 0).2
  rcases lt_trichotomy (x 0) c with hc | hc | hc
  · -- both ends below the threshold: free cancellation
    have hstep : annulusWord [3, 2] 0 1 a b c x ++ [(0, true)] =
        annulusWord [3, 2] 0 1 a b c (x + Pi.single 0 1) := by
      rw [annulusWord_eq c hxa, annulusWord_eq c hza, z0, z1, z2, z3, ite_eq_left hc.le,
        ite_eq_left (by omega : x 0 + 1 ≤ c),
        show (x 0 + 1 - a 0).toNat = (x 0 - a 0).toNat + 1 by omega, List.replicate_succ']
      simp
    rw [List.append_cons, hstep]
    exact exists_wordHomotopy_append_invRev _ a _ _
  · -- the threshold crossing: the rectangle conjugated by the tail
    subst hc
    have hsplit : List.replicate (x 0 - a 0).toNat ((0 : Fin 4), true) ++
        (0, true) :: List.replicate (b 0 - (x 0 + 1)).toNat (0, true) =
          List.replicate (b 0 - a 0).toNat (0, true) := by
      rw [show (b 0 - a 0).toNat = (x 0 - a 0).toNat + ((b 0 - (x 0 + 1)).toNat + 1) by omega,
        List.replicate_add, List.replicate_succ]
    have hloop : annulusWord [3, 2] 0 1 a b (x 0) x ++ (0, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b (x 0) (x + Pi.single 0 1)) =
          (List.replicate (x 3 - a 3).toNat ((3 : Fin 4), true) ++
            List.replicate (x 2 - a 2).toNat (2, true)) ++
          (List.replicate (x 1 - a 1).toNat ((1 : Fin 4), true) ++
            (List.replicate (x 0 - a 0).toNat ((0 : Fin 4), true) ++
              (0, true) :: List.replicate (b 0 - (x 0 + 1)).toNat (0, true)) ++
            List.replicate (x 1 - a 1).toNat (1, false) ++
              List.replicate (b 0 - a 0).toNat (0, false)) ++
          FreeGroup.invRev (List.replicate (x 3 - a 3).toNat ((3 : Fin 4), true) ++
            List.replicate (x 2 - a 2).toNat (2, true)) := by
      rw [annulusWord_eq _ hxa, annulusWord_eq _ hza, z0, z1, z2, z3, ite_eq_left le_rfl,
        ite_eq_right (by omega)]
      simp [FreeGroup.invRev_append, invRev_replicate]
    rw [hloop, hsplit]
    have hy : pathEnd (Pi.single · 1) a (List.replicate (x 3 - a 3).toNat ((3 : Fin 4), true) ++
        List.replicate (x 2 - a 2).toNat (2, true)) =
          a + (x 3 - a 3).toNat • Pi.single 3 1 + (x 2 - a 2).toNat • Pi.single 2 1 := by
      rw [pathEnd_append, pathEnd_replicate, pathEnd_replicate]
    have hx' := hx.2
    have hz' := hz.2
    rw [mem_integerBox_iff] at hx' hz'
    rw [z0, z1, z2, z3] at hz'
    have h1 := hx.1 1
    have h2 := hx.1 2
    have h3 := hx.1 3
    have ha1 := ha 1
    have hab0 := hab 0
    refine exists_wordHomotopy_conj _ a _ _ _ (exists_wordHomotopy_rectangle ha hab hb hD
      (by rw [hy]; simp) (by rw [hy]; simp) (by rw [hy]; simp; omega) (by rw [hy]; simp; omega)
      (by omega) ?_)
    rw [hy]
    simp
    omega
  · -- both ends beyond the threshold: one backtrack, then free cancellation
    have hstep : annulusWord [3, 2] 0 1 a b c (x + Pi.single 0 1) ++ [(0, false)] =
        annulusWord [3, 2] 0 1 a b c x := by
      rw [annulusWord_eq c hxa, annulusWord_eq c hza, z0, z1, z2, z3, ite_eq_right (not_le.2 hc),
        ite_eq_right (by omega : ¬x 0 + 1 ≤ c),
        show (b 0 - x 0).toNat = (b 0 - (x 0 + 1)).toNat + 1 by omega, List.replicate_succ']
      simp
    rw [← hstep, List.append_assoc, List.singleton_append]
    obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_append_invRev (Pi.single · 1) a
      (annulusWord [3, 2] 0 1 a b c (x + Pi.single 0 1)) (fun f ↦
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b') (n := 3 * D ^ 2)
    exact ⟨WordHomotopy.cancel _ (0, false) _ H, hA, hF⟩

end BoxShell

/-! ### The shell theorem -/

/-- **The local shell theorem** (Codex rs73 §2, §§3.2–3.4; rs78 §5): in the four-dimensional
box `E = [a, b]` with a nonempty hole `H = [a′, b′]` strictly inside it (`a < a′ ≤ b′ < b`), with
the shell tree of `annulusWord` (tail `3, 2`, then `1`, `0`; threshold `a′₀ - 1 ≤ c ≤ b′₀`), for
every link `⟨x, μ⟩` of `E ∖ H` (both ends in `E ∖ H`) the fundamental loop
`σ_x (μ, +) σ_{x + e_μ}⁻¹` contracts through at most `3 D²` exchanges, `D` any bound of the side
lengths `b_i - a_i`, every face having its four corners in `E ∖ H`.

This is the theorem for ACTUAL NESTED BOXES only, NOT the source statement: the source's last
annulus of CMP 122 (1989) 355, p. 382 (B:779–787) is identified with such a shell only for box
components (Codex rs78 §5); the hull preparation changes it (rs78 §1) and a non-box component can
carry an essential period (Codex rs79, Divergences RS44-FILLING, CMP122-PERIOD). The coefficient
`3` replaces the printed `6 D_h²`, which is false at the scale of the generating field
(`LastAnnulusCounterexample.not_forall_norm_gaugeTransform_annulusFrame_sub_one_lt`); its
sharpness (rs73 §3.5) is not formalized here. -/
theorem exists_wordHomotopy_annulusWord_loop {a b a' b' : Fin 4 → ℤ} {c : ℤ}
    (ha : ∀ i, a i < a' i) (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i)
    (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ} (hD : ∀ i, b i - a i ≤ D)
    {x : Fin 4 → ℤ} {μ : Fin 4} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b') :
    ∃ H : WordHomotopy (annulusWord [3, 2] 0 1 a b c x ++ (μ, true) ::
        FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have key : ∀ ν : Fin 4, ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by decide
  rcases key μ with rfl | rfl | rfl | rfl
  · exact BoxShell.exists_wordHomotopy_loop_zero ha hab hb hc₁ hc₂ hD hx hz
  · exact BoxShell.exists_wordHomotopy_loop_one ha hb hc₁ hc₂ hD hx hz
  · exact BoxShell.exists_wordHomotopy_loop_two ha hb hc₁ hc₂ hD hx hz
  · exact BoxShell.exists_wordHomotopy_loop_three ha hab hb hc₁ hc₂ hD hx hz

/-- **A common exterior stem** (Codex rs73 §4, rs78 §6): with the contours prefixed by a stem `A`
from a root `r` to the corner `a`, the fundamental loop contracts from `r` through the same
exchanges, with the same faces. -/
theorem exists_wordHomotopy_stem_annulusWord_loop {a b a' b' : Fin 4 → ℤ} {c : ℤ}
    (ha : ∀ i, a i < a' i) (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i)
    (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ} (hD : ∀ i, b i - a i ≤ D)
    {x : Fin 4 → ℤ} {μ : Fin 4} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b') {r : Fin 4 → ℤ}
    {A : List (Fin 4 × Bool)} (hA : pathEnd (Pi.single · 1) r A = a) :
    ∃ H : WordHomotopy ((A ++ annulusWord [3, 2] 0 1 a b c x) ++ (μ, true) ::
        FreeGroup.invRev (A ++ annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) r,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  rw [show (A ++ annulusWord [3, 2] 0 1 a b c x) ++ (μ, true) ::
      FreeGroup.invRev (A ++ annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)) =
        A ++ (annulusWord [3, 2] 0 1 a b c x ++ (μ, true) ::
          FreeGroup.invRev (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1))) ++
            FreeGroup.invRev A by simp [FreeGroup.invRev_append]]
  exact exists_wordHomotopy_conj _ r A _ _ (hA ▸ exists_wordHomotopy_annulusWord_loop ha hab hb
    hc₁ hc₂ hD hx hz)

/-- **The axial-gauge value on a link of the shell** (Codex rs78 (12), rs76 (4.3); CMP 122 (1989)
355, p. 382, lines 787–805, reduction, NOT the source statement: the shell is that of actual
nested boxes, `exists_wordHomotopy_annulusWord_loop`). Let `V″ = V′ V₀` with `V′ = 1` on the
links of the contours of the two ends of a link `⟨x, μ⟩` of `E ∖ H`, `V″` within `ε` of `1` on
every plaquette with its corners in `E ∖ H` and the background `V₀` within `η` of `1` on the links
of the two contours and on `⟨x, μ⟩`. Then `‖V′(x, μ) - 1‖ ≤ 3 D² ε + (10 D + 1) η`. -/
theorem norm_sub_one_le_of_annulusWord {A : Type*} [CStarAlgebra A]
    {V₀ V' : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary A} {ε η : ℝ} (hε₀ : 0 ≤ ε) (hη₀ : 0 ≤ η)
    {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i) (hab : ∀ i, a' i ≤ b' i)
    (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ}
    (hD : ∀ i, b i - a i ≤ D) {x : Fin 4 → ℤ} {μ : Fin 4}
    (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b')
    (hV'x : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x), V' l = 1)
    (hV'z : ∀ l ∈ pathLinks (Pi.single · 1) a
      (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)), V' l = 1)
    (hε : ∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4), p.site ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) p : unitary A) : A) - 1‖ ≤ ε)
    (hηx : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hηz : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hη : ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η) :
    ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ 3 * D ^ 2 * ε + (10 * D + 1) * η := by
  obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_annulusWord_loop ha hab hb hc₁ hc₂ hD hx hz
  have hxe := pathEnd_annulusWord (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide) (by decide)
    (c := c) hx.1
  have hze := pathEnd_annulusWord (rest := [3, 2]) (μ₁ := 0) (μ₂ := 1) (by decide) (by decide)
    (c := c) hz.1
  have key := norm_sub_one_le_of_wordHomotopy hxe hze hV'x hV'z H
    (fun p hp ↦ hε p.1 (hF p hp).1 (hF p hp).2.1 (hF p hp).2.2.1 (hF p hp).2.2.2) hηx hηz hη
  have hlx : ((annulusWord [3, 2] 0 1 a b c x).length : ℝ) ≤ 5 * D := by
    exact_mod_cast BoxShell.length_annulusWord_le c hx.1 hD
  have hlz : ((annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)).length : ℝ) ≤ 5 * D := by
    exact_mod_cast BoxShell.length_annulusWord_le c hz.1 hD
  have hA' : (H.area : ℝ) ≤ 3 * D ^ 2 := by exact_mod_cast hA
  refine key.trans (add_le_add (mul_le_mul_of_nonneg_right hA' hε₀)
    (mul_le_mul_of_nonneg_right ?_ hη₀))
  linarith


/-- **The threshold `δ′/(24 R⁴)` of CMP 122 (1989) 355, p. 382, line 807, on the shell of nested
boxes** (Codex rs73, rs76, rs78; reduction, NOT the source statement). The corrected filling
`F = 3 D²` (`exists_wordHomotopy_annulusWord_loop`, degree `2` in `D`) is the filling input of
the rs76 absorption (`BalabanParameters.le_three_mul_lengthR_pow_four`): if the side lengths
satisfy `D ≤ C R^{1+β₀}` (`R = R(y)`, `C ≥ 0`, `β₀ < 1`), `t = log y ≥ max 1 (C^{1/(r(1-β₀))})`,
the faces of `E ∖ H` are within the printed `ε = δ′/(24 R⁴)` and the background remainder is
`(10 D + 1) η ≤ δ′/8`, then `‖V′(x, μ) - 1‖ ≤ δ′/4` and `‖arg V′(x, μ)‖ < δ′`, with the printed
`24`. The inputs the source identification owes (Divergences RS44-FILLING): the last annulus of
B:779 as a shell of nested boxes at the generating scale, the bound `D ≤ C R^{1+β₀}` of its bond
diameter (Codex rs73 §5: `D ≤ 100 L M R_{h+1}`), and the background remainder
(`background_remainder_le`). -/
theorem norm_argSelfAdjoint_lt_of_annulusWord (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L)
    (hr : 0 < 𝔭.r) {C β₀ : ℝ} (hC : 0 ≤ C) (hβ : β₀ < 1) {y : ℝ}
    (hy : max 1 (C ^ (1 / (𝔭.r * (1 - β₀)))) ≤ Real.log y) {δ : ℝ} (hδ : 0 < δ)
    {A : Type*} [CStarAlgebra A] {V₀ V' : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary A} {η : ℝ}
    (hη₀ : 0 ≤ η) {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ i, a i < a' i)
    (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0)
    {D : ℕ} (hD : ∀ i, b i - a i ≤ D) (hDR : (D : ℝ) ≤ C * (𝔭.lengthR L y : ℝ) ^ (1 + β₀))
    {x : Fin 4 → ℤ} {μ : Fin 4} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b')
    (hV'x : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x), V' l = 1)
    (hV'z : ∀ l ∈ pathLinks (Pi.single · 1) a
      (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)), V' l = 1)
    (hε : ∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4), p.site ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) p : unitary A) : A) - 1‖ ≤
        δ / (24 * (𝔭.lengthR L y : ℝ) ^ 4))
    (hηx : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hηz : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hη : ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η) (hκ : (10 * D + 1) * η ≤ δ / 8) :
    ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ δ / 4 ∧ ‖Unitary.argSelfAdjoint (V' ⟨x, μ⟩)‖ < δ := by
  have hR := 𝔭.lengthR_pos (L := L) (by omega) y
  have hV := norm_sub_one_le_of_annulusWord (by positivity) hη₀ ha hab hb hc₁ hc₂ hD hx hz hV'x
    hV'z hε hηx hηz hη
  have h1 : (D : ℝ) ^ 2 ≤ (C * (𝔭.lengthR L y : ℝ) ^ (1 + β₀)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hDR 2
  have h2 : (C * (𝔭.lengthR L y : ℝ) ^ (1 + β₀)) ^ 2 =
      C ^ 2 * (𝔭.lengthR L y : ℝ) ^ (2 + 2 * β₀) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hR.le,
      show (1 + β₀) * ((2 : ℕ) : ℝ) = 2 + 2 * β₀ by push_cast; ring]
  have hF : (3 * D ^ 2 : ℝ) ≤ 3 * (𝔭.lengthR L y : ℝ) ^ 4 :=
    𝔭.le_three_mul_lengthR_pow_four hL hr hC hβ hy (by
      calc (3 * D ^ 2 : ℝ) ≤ 3 * (C * (𝔭.lengthR L y : ℝ) ^ (1 + β₀)) ^ 2 := by linarith
        _ = 3 * C ^ 2 * (𝔭.lengthR L y : ℝ) ^ (2 + 2 * β₀) := by rw [h2]; ring)
  exact norm_argSelfAdjoint_lt_of_norm_sub_one_le hR hδ hV hF hκ

end LatticeGauge
