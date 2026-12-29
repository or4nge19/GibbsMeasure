/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSymmetry
public import GibbsMeasure.Model.LatticeGauge.ParameterCubeCells
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# Covariance of the weakened photon kernels

MBM1.tex:1322–1331: "coordinate sign changes preserve the ordered shortest paths, and
translations by the relevant center lattice preserve the parameter cubes. [...] Hence
`H_k^{ph}(s)` is covariant under coordinate sign changes and `M` translations". MBM1 claims no
covariance under permutations of the axes: the paths `Pth(p, p')` run in the coordinate order
`1, 2, 3` (MBM1.tex:1115). Every statement here is for `r.right = 1` (sign changes only).

On the fine torus `(ℤ/n N)^ι`, `N = M K` (`n`, `M`, `K` odd), the symmetry of the parameter cubes
of side `n M` with sign changes `r` and cube translation `a` is `blockSymm (n M) r a`; it is the
block symmetry `blockSymm n r a'` of the `n`-blocks, `a' = M a + c₀ - r c₀`, `c₀ = ⌊M/2⌋`
(`AffineSignedPerm.blockSymm_mul_eq`), and acts on the cube labels by `blockSymm 1 r a` and on the
coarse links by the cubical link map of `blockSymm 1 r a'`.

* `blockSymm_smul_fineCenter`: the centre of the cube `c` goes to the centre of `r c + a`.
* `minimizerParams_eq_biUnion`: `P'(c, b')` as the union over the two ends of `b'`.
* `minimizerParams_linkMap_blockSymm`: `P'(g c, g b') = g P'(c, b')`, MBM1's "the parameter
  products transform accordingly" for the column parameters of `H(s)`. The odd torus
  (MBM1.tex:209, `ℓ / (L M)` odd; MBM1.tex:1116–1117) is forced: on an even cycle the shortest
  path to the antipode is not reflected onto the shortest path (`ZMod.valMinAbs_neg_of_odd`,
  `ZMod.valMinAbs_neg_natCast_ne`).
* `linkCutoff_linkMap_blockSymm`: `χ_{g c}(G b) = χ_c(b)`, MBM1's "`χ_c` transform[s]
  accordingly"; a reversed fine link keeps its midpoint on the odd torus
  (`ZMod.abs_valMinAbs_add_one_sub_half_of_odd`).
* `minimizerWeight_linkMap_blockSymm`: `w(G b, g' b'; s) = w(b, b'; s ∘ g)`, the weight with the
  parameters transformed as well.
* `weakenedLineMinimizer_linkMap_blockSymm`: `H(s)(G b, g' b') = ε(b) ε(b') H(s ∘ g)(b, b')`,
  MBM1's "`H_k^{ph}(s)` is covariant under coordinate sign changes and `M` translations [...] with
  the parameters transformed as well", from the covariance of `H`
  (`lineLandauMinimizer_single_linkMap_blockSymm`) and of the weight.
* `weakenedSliceCovarianceRoot_sliceBasisSignedPerm`: on the fine torus `(ℤ/L N)^ι` with the
  cubes of side `L M`, `C^{1/2}(s)(Π Υ, Π Υ') = σ(Π Υ) σ(Π Υ') C^{1/2}(s ∘ g)(Υ, Υ')`, MBM1's
  "`C_k^{1/2}(s)` [is covariant] under coordinate sign changes and `LM` translations, with the
  parameters transformed as well": `Π` the signed permutation of the basis `{e_i^y} ∪ {δ_b}`
  (`sliceBasisSignedPerm`, MBM1's "the basis transforms by a signed permutation"), commuting with
  `Eᵀ C_k^{1/2} E` (`commute_sliceBasisSignedPerm_sliceCovarianceRoot`), and the root parameters
  `P''(Π Υ, Π Υ') = g P''(Υ, Υ')` (`rootParams_sliceBasisSignedPerm`; sites and points:
  `sliceBasisSites_sliceBasisSignedPerm`, `sliceBasisPoints_sliceBasisSignedPerm`).

## References

* MBM1 (*Maxwell block analysis*), §5 (photon-weakened-definitions, the closing paragraph).
-/

@[expose] public section

open Finset Function AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The odd torus is forced** for the sign covariance of the offsets: on the cycle `ℤ/2m` the
antipode `m` has `valMinAbs (-m) = m ≠ -m = -valMinAbs m`. -/
theorem _root_.ZMod.valMinAbs_neg_natCast_ne {m : ℕ} (hm : 0 < m) :
    (-(m : ZMod (2 * m))).valMinAbs ≠ -(m : ZMod (2 * m)).valMinAbs := by
  have hneg : -(m : ZMod (2 * m)) = m := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hv : (m : ZMod (2 * m)).valMinAbs = m := by
    have : NeZero (2 * m) := ⟨by omega⟩
    rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast_of_lt (by omega)]
    split_ifs <;> omega
  rw [hneg, hv]
  omega

/-- **On an odd cycle the midpoint `Z + 1/2` has one distance to `0`**: the two ends give
`|(Z + 1)_min - 1/2| = |Z_min + 1/2|` (MBM1.tex:1137–1138, "represented with modulus at most
`ℓ/2`", `ℓ` odd). -/
theorem _root_.ZMod.abs_valMinAbs_add_one_sub_half_of_odd {m : ℕ} (hm : Odd m) (Z : ZMod m) :
    |((Z + 1).valMinAbs : ℝ) - 1 / 2| = |(Z.valMinAbs : ℝ) + 1 / 2| := by
  have : NeZero m := ⟨by rintro rfl; exact absurd hm (by decide)⟩
  obtain ⟨k, hk⟩ := hm
  have hV := ZMod.valMinAbs_mem_Ioc Z
  have hW := ZMod.valMinAbs_mem_Ioc (Z + 1)
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (Z.valMinAbs + 1) (Z + 1).valMinAbs m).1
    (by simp)
  have hmZ : (m : ℤ) = 2 * k + 1 := by rw [hk]; push_cast; ring
  rw [hmZ] at hV hW hl
  obtain ⟨hV1, hV2⟩ := hV
  obtain ⟨hW1, hW2⟩ := hW
  have hl' : l = 0 ∨ l = -1 := by
    rcases lt_trichotomy l 0 with h | h | h
    · rcases lt_or_eq_of_le (show l ≤ -1 by omega) with h' | h'
      · have : (2 * k + 1 : ℤ) * l ≤ -2 * (2 * k + 1) := by nlinarith
        omega
      · exact Or.inr h'
    · exact Or.inl h
    · have : (2 * k + 1 : ℤ) ≤ (2 * k + 1) * l := by nlinarith
      omega
  have key : ((Z + 1).valMinAbs : ℝ) - 1 / 2 = (Z.valMinAbs : ℝ) + 1 / 2 ∨
      ((Z + 1).valMinAbs : ℝ) - 1 / 2 = -((Z.valMinAbs : ℝ) + 1 / 2) := by
    rcases hl' with rfl | rfl
    · left
      have : (Z + 1).valMinAbs = Z.valMinAbs + 1 := by linarith
      rw [this]; push_cast; ring
    · right
      have h1 : (Z + 1).valMinAbs + Z.valMinAbs = 0 := by omega
      have h1' : ((Z + 1).valMinAbs : ℝ) + Z.valMinAbs = 0 := by exact_mod_cast h1
      linarith
  rcases key with h | h <;> rw [h]
  rw [abs_neg]

variable {n N M K : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- **The block symmetries move the centres of the parameter cubes**: on `(ℤ/n N)^ι`, `N = M K`,
`blockSymm (n M) r a` sends the centre of the cube `c` to the centre of `r c + a`. -/
theorem blockSymm_smul_fineCenter [NeZero K] (hN : M * K = N) (r : SignedPerm ι) (a : ι → ℤ)
    (c : ι → ZMod K) :
    blockSymm (n * M) r a • fineCenter (N := N) n M c = fineCenter n M (blockSymm 1 r a • c) := by
  have key : ∀ T, n * M * K = T → blockSymm (n * M) r a •
      (fun ν ↦ cubeCorner (n * M) T (c ν) + ((n * M / 2 : ℕ) : ZMod T)) =
      fun ν ↦ cubeCorner (n * M) T ((blockSymm 1 r a • c) ν) + ((n * M / 2 : ℕ) : ZMod T) := by
    rintro T rfl
    have hc : ∀ k : ι → ZMod K, (fun ν ↦ cubeCorner (n * M) (n * M * K) (k ν) +
        ((n * M / 2 : ℕ) : ZMod (n * M * K))) = torusBlockCenter (n * M) K k := by
      intro k
      ext μ
      simp only [cubeCorner, torusBlockCenter]
      push_cast
      rfl
    rw [hc, hc, blockSymm_smul_torusBlockCenter]
  exact key (n * N) (by rw [mul_assoc, hN])

variable [NeZero n] [NeZero N] [NeZero K]

omit [NeZero n] [NeZero N] in
/-- `P'(c, b')` is the union, over the two ends `z` of `b'`, of the paths from the centre of `c` to
the centre of the block `z`. -/
theorem minimizerParams_eq_biUnion (c : ι → ZMod K)
    (b : LatticeLink (ι → ZMod N) ι) :
    minimizerParams n M K c b = paramCubesMeeting (n * M) K
      (({b.site, b.site + Pi.single b.dir 1} : Finset (ι → ZMod N)).biUnion fun z ↦
        rectilinearPath (fineCenter (N := N) n M c)
          fun ν ↦ (torusBlockCenter n N z ν - fineCenter (N := N) n M c ν).valMinAbs) := by
  rw [biUnion_insert, singleton_biUnion]
  rfl

omit [NeZero n] in
/-- **The column parameters are covariant under sign changes and cube translations** (MBM1.tex:
1322–1331): for `r` without permutation of the axes, `g = blockSymm 1 r a` on the cube labels,
and the cubical link map of `g' = blockSymm 1 r a'`, `a' = M a + c₀ - r c₀`, `c₀ = ⌊M/2⌋`, on the
coarse links, `P'(g c, g' b') = g P'(c, b')`, on an odd torus (`n`, `M`, `K` odd: MBM1.tex:137,
209). -/
theorem minimizerParams_linkMap_blockSymm (hN : M * K = N) (hn : Odd n)
    (hM : Odd M) (hK : Odd K) (r : SignedPerm ι) (hr : r.right = 1) (a : ι → ℤ)
    (c : ι → ZMod K) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerParams n M K (blockSymm 1 r a • c)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
          (fun i ↦ r.left (r.right i)) b') =
      (minimizerParams n M K c b').image (blockSymm 1 r a • ·) := by
  set a' : ι → ℤ := (M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)
  have hG : blockSymm (n * M) r a = blockSymm n r a' := by
    rw [mul_comm, blockSymm_mul_eq hn hM]
  have hodd : Odd (n * N) := by
    rw [← hN]
    exact Nat.odd_mul.2 ⟨hn, Nat.odd_mul.2 ⟨hM, hK⟩⟩
  have hφ : ∀ (x : ι → ZMod N) i,
      (MulAction.toPerm (blockSymm 1 r a') : Equiv.Perm (ι → ZMod N)) (x + Pi.single i 1) =
        (MulAction.toPerm (blockSymm 1 r a') : Equiv.Perm (ι → ZMod N)) x +
          (r.left (r.right i) : ℤ) • Pi.single (r.right i) 1 :=
    fun x i ↦ by
      simpa only [MulAction.toPerm_apply, blockSymm_right] using
        AffineSignedPerm.smul_add_single (blockSymm 1 r a') x i
  have hset : ∀ l : LatticeLink (ι → ZMod N) ι,
      (∀ y, (y = l.site ∨ y = l.site + Pi.single l.dir 1) ↔
        (y = blockSymm 1 r a' • b'.site ∨
          y = blockSymm 1 r a' • (b'.site + Pi.single b'.dir 1))) →
      ({l.site, l.site + Pi.single l.dir 1} : Finset (ι → ZMod N)) =
        ({b'.site, b'.site + Pi.single b'.dir 1} : Finset (ι → ZMod N)).image
          (blockSymm 1 r a' • ·) := by
    intro l hl
    ext y
    simp only [mem_insert, mem_singleton, mem_image, hl]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨z, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hpath : ∀ z : ι → ZMod N, rectilinearPath (fineCenter (N := N) n M (blockSymm 1 r a • c))
      (fun ν ↦ (torusBlockCenter n N (blockSymm 1 r a' • z) ν -
        fineCenter (N := N) n M (blockSymm 1 r a • c) ν).valMinAbs) =
      (rectilinearPath (fineCenter (N := N) n M c)
        fun ν ↦ (torusBlockCenter n N z ν - fineCenter (N := N) n M c ν).valMinAbs).image
          (blockSymm (n * M) r a • ·) := by
    intro z
    rw [image_smul_rectilinearPath_valMinAbs hodd _ (by rw [blockSymm_right]; exact hr),
      blockSymm_smul_fineCenter hN, hG, blockSymm_smul_torusBlockCenter]
  rw [minimizerParams_eq_biUnion, minimizerParams_eq_biUnion,
    hset _ (eq_or_eq_linkMap_iff (e := fun i ↦ (Pi.single i 1 : ι → ZMod N)) hφ b'),
    image_biUnion]
  simp only [hpath]
  rw [← biUnion_image]
  exact paramCubesMeeting_image_blockSymm_smul (by rw [mul_assoc, hN]) r a _

omit [NeZero n] [NeZero N] in
/-- **The row cutoffs are covariant under sign changes and cube translations** (MBM1.tex:
1322–1331): for `r` without permutation of the axes, `χ_{g c}(G b) = χ_c(b)`, `g = blockSymm 1 r a`
on the cube labels and the cubical link map of `G = blockSymm (n M) r a` on the fine links, on an
odd fine torus (MBM1.tex:209). A reversed link keeps its midpoint
(`ZMod.abs_valMinAbs_add_one_sub_half_of_odd`) and `φ` is even. -/
theorem linkCutoff_linkMap_blockSymm (hN : M * K = N) (hodd : Odd (n * N)) (r : SignedPerm ι)
    (hr : r.right = 1) (a : ι → ℤ) (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    linkCutoff n M (blockSymm 1 r a • c)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
          (fun i ↦ r.left (r.right i)) b) = linkCutoff n M c b := by
  set G := blockSymm (n * M) r a with hG
  have hZ : ∀ ν, (G • b.site) ν - (G • fineCenter n M c) ν =
      r.left ν • (b.site ν - fineCenter n M c ν) := fun ν ↦ by
    have h := AffineSignedPerm.smul_add_eq G (fineCenter n M c) (b.site - fineCenter n M c)
    rw [add_sub_cancel] at h
    rw [h, hG, blockSymm_right, Pi.add_apply, add_sub_cancel_left, SignedPerm.smul_apply, hr,
      inv_one, Equiv.Perm.one_apply, Pi.sub_apply]
  have hφ : ∀ {A B : ℝ}, |A| = |B| →
      Real.smoothstepBump (A / (n * M : ℕ)) = Real.smoothstepBump (B / (n * M : ℕ)) := fun h ↦ by
    rw [Real.smoothstepBump_eq, Real.smoothstepBump_eq, abs_div, abs_div, h]
  have hoff : ∀ ν, ν ≠ b.dir →
      |(((G • b.site) ν - (G • fineCenter n M c) ν).valMinAbs : ℝ)| =
        |((b.site ν - fineCenter n M c ν).valMinAbs : ℝ)| := fun ν _ ↦ by
    rw [hZ, ZMod.valMinAbs_units_smul_of_odd hodd]
    rcases Int.units_eq_one_or (r.left ν) with hu | hu <;> simp [hu]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [linkMap_apply, hr]
  simp only [Equiv.Perm.one_apply, MulAction.toPerm_apply]
  unfold linkCutoff
  rw [← blockSymm_smul_fineCenter hN r a c]
  rcases Int.units_eq_one_or (r.left b.dir) with h1 | h1
  · simp only [edgeLink, h1, ↓reduceIte]
    refine prod_congr rfl fun ν _ ↦ hφ ?_
    rcases eq_or_ne ν b.dir with rfl | hν
    · rw [hZ, h1, one_smul]
    · rw [Pi.single_eq_of_ne hν, add_zero, add_zero]
      exact hoff ν hν
  · simp only [edgeLink, h1, hne, ↓reduceIte]
    refine prod_congr rfl fun ν _ ↦ hφ ?_
    rcases eq_or_ne ν b.dir with rfl | hν
    · have e1 : (G • b.site - Pi.single b.dir 1 : ι → ZMod (n * N)) b.dir -
          (G • fineCenter n M c) b.dir =
          -(b.site b.dir - fineCenter n M c b.dir + 1) := by
        rw [Pi.sub_apply, Pi.single_eq_same, sub_right_comm, hZ, h1, Units.neg_smul, one_smul]
        ring
      rw [e1, ZMod.valMinAbs_neg_of_odd hodd, Pi.single_eq_same, Int.cast_neg,
        ← ZMod.abs_valMinAbs_add_one_sub_half_of_odd hodd, abs_sub_comm]
      congr 1
      ring
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hν, sub_zero, Pi.single_eq_of_ne hν, add_zero,
        add_zero]
      exact hoff ν hν

omit [NeZero n] in
/-- **The weight is covariant** (MBM1.tex:1322–1331, "the parameter products transform
accordingly"): `w(G b, g' b'; s) = w(b, b'; s ∘ g)` for sign changes `r` and the cube translation
`a`, with `G`, `g'`, `g` the actions on the fine links, the coarse links and the cube labels, on an
odd torus (`n`, `M`, `K` odd: MBM1.tex:137, 209). -/
theorem minimizerWeight_linkMap_blockSymm (hN : M * K = N) (hn : Odd n) (hM : Odd M)
    (hK : Odd K) (r : SignedPerm ι) (hr : r.right = 1) (a : ι → ℤ) (s : (ι → ZMod K) → ℂ)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K s
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
          (fun i ↦ r.left (r.right i)) b)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
          (fun i ↦ r.left (r.right i)) b') =
      minimizerWeight n M K (fun x ↦ s (blockSymm 1 r a • x)) b b' := by
  have hodd : Odd (n * N) := by
    rw [← hN]
    exact Nat.odd_mul.2 ⟨hn, Nat.odd_mul.2 ⟨hM, hK⟩⟩
  rw [minimizerWeight, minimizerWeight]
  conv_lhs => rw [← Equiv.sum_comp (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod K))]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [MulAction.toPerm_apply, linkCutoff_linkMap_blockSymm hN hodd r hr a c b,
    minimizerParams_linkMap_blockSymm hN hn hM hK r hr a c b',
    prod_image fun x _ y _ h ↦ MulAction.injective (blockSymm 1 r a) h]

/-- **The weakened minimiser is covariant** (MBM1.tex:1322–1331: "Hence `H_k^{ph}(s)` is covariant
under coordinate sign changes and `M` translations [...] with the parameters transformed as
well"): for sign changes `r` and the cube translation `a`, on an odd torus (`n`, `M`, `K` odd),
`H(s)(G b, g' b') = ε(b) ε(b') H(s ∘ g)(b, b')`, `ε(b) = r.left b.dir` the orientation sign. -/
theorem weakenedLineMinimizer_linkMap_blockSymm (hN : M * K = N) (hn : Odd n) (hM : Odd M)
    (hK : Odd K) (r : SignedPerm ι) (hr : r.right = 1) (a : ι → ℤ) (s : (ι → ZMod K) → ℂ)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    weakenedLineMinimizer n M K s
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
          (fun i ↦ r.left (r.right i)) b)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
          (fun i ↦ r.left (r.right i)) b') =
      ((r.left (r.right b.dir) : ℤ) : ℂ) * ((r.left (r.right b'.dir) : ℤ) : ℂ) *
        weakenedLineMinimizer n M K (fun x ↦ s (blockSymm 1 r a • x)) b b' := by
  have hG : blockSymm (n * M) r a = blockSymm (n ^ 1) r ((M : ℤ) • a +
      (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) := by
    rw [pow_one, mul_comm, blockSymm_mul_eq hn hM]
  have hH : (lineLandauMinimizer n N 1 (Pi.single (linkMap (fun i ↦ Pi.single i 1)
      (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
        r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) b') 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
      (linkMap (fun i ↦ Pi.single i 1)
        (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
        (fun i ↦ r.left (r.right i)) b) =
      ((r.left (r.right b.dir) : ℤ) : ℝ) * ((r.left (r.right b'.dir) : ℤ) : ℝ) *
        (lineLandauMinimizer n N 1 (Pi.single b' 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ) b := by
    rw [hG]
    exact lineLandauMinimizer_single_linkMap_blockSymm hn r _ 1 b b'
  rw [weakenedLineMinimizer, weakenedLineMinimizer,
    minimizerWeight_linkMap_blockSymm hN hn hM hK r hr a s b b', hH]
  push_cast
  ring

section RootCovariance

variable {L : ℕ} [NeZero L] {κ : Type*}

/-- **The sites of the basis vectors are covariant**: `St(Π Υ) = G St(Υ)`. -/
theorem sliceBasisSites_sliceBasisSignedPerm (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1)
    (a : ι → ℤ) (t : κ → ℤˣ) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    sliceBasisSites L N ((sliceBasisSignedPerm N hL hr a t).right Υ) =
      (sliceBasisSites L N Υ).image (blockSymm L r a • ·) := by
  rcases Υ with ⟨y, i⟩ | f
  · ext x
    simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
      Prod.map_apply, sliceBasisSites, mem_filter, mem_univ, true_and, mem_image,
      MulAction.toPerm_apply]
    have hidx : ∀ x : ι → ZMod (L * N), torusBlockIndex L N (blockSymm L r a • x) =
        blockSymm 1 r a • torusBlockIndex L N x := cubeIndex_blockSymm_smul hL rfl r a
    constructor
    · intro hx
      refine ⟨(blockSymm L r a)⁻¹ • x, MulAction.injective (blockSymm 1 r a) ?_,
        smul_inv_smul _ _⟩
      dsimp only
      rw [← hidx, smul_inv_smul, hx]
    · rintro ⟨x, hx, rfl⟩
      rw [hidx, hx]
  · have hφ := isCubical_toPerm_blockSymm (M := L * N) L r a
    ext x
    simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.Perm.subtypePerm_apply, sliceBasisSites, mem_insert, mem_singleton, mem_image]
    rw [eq_or_eq_linkMap_iff hφ]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨z, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- **The points of the basis vectors are covariant**: `Pt(Π Υ) = G Pt(Υ)`. -/
theorem sliceBasisPoints_sliceBasisSignedPerm (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1)
    (a : ι → ℤ) (t : κ → ℤˣ) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    sliceBasisPoints L N ((sliceBasisSignedPerm N hL hr a t).right Υ) =
      (sliceBasisPoints L N Υ).image (blockSymm L r a • ·) := by
  rcases Υ with ⟨y, i⟩ | f
  · simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
      Prod.map_apply, sliceBasisPoints, image_singleton, MulAction.toPerm_apply,
      blockSymm_smul_torusBlockCenter]
  · exact sliceBasisSites_sliceBasisSignedPerm hL hr a t (.inr f)


/-- **The root parameters are covariant under sign changes and `L M` translations**
(MBM1.tex:1322–1331, "with the parameters transformed as well"): for a sign change `r`, the
corner translation `a` (`g = blockSymm 1 r a` on `(ℤ/K)^ι`) and the fine symmetry
`G = blockSymm (L M) r a = blockSymm L r a'`, `a' = M a + c₀ - r c₀`, `c₀ = ⌊M/2⌋`, on an odd
torus: `P''(Π Υ, Π Υ') = g P''(Υ, Υ')`. -/
theorem rootParams_sliceBasisSignedPerm (hN : M * K = N) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    {r : SignedPerm ι} (hr : r.right = 1) (a : ι → ℤ) (t : κ → ℤˣ)
    (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    rootParams L M K
        ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ)
        ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ') =
      (rootParams L M K Υ Υ').image (blockSymm 1 r a • ·) := by
  have hG : blockSymm (L * M) r a = blockSymm L r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
      r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) := by
    rw [mul_comm, blockSymm_mul_eq hL hM]
  have hodd : Odd (L * N) := by
    rw [← hN]
    exact Nat.odd_mul.2 ⟨hL, Nat.odd_mul.2 ⟨hM, hK⟩⟩
  have hpath : ∀ p : (ι → ZMod (L * N)) × (ι → ZMod (L * N)),
      rectilinearPath (blockSymm (L * M) r a • p.1)
          (fun ν ↦ ((blockSymm (L * M) r a • p.2) ν - (blockSymm (L * M) r a • p.1) ν).valMinAbs) =
        (rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs).image
          (blockSymm (L * M) r a • ·) := fun p ↦
    (image_smul_rectilinearPath_valMinAbs hodd _ (by rw [blockSymm_right]; exact hr) p.1 p.2).symm
  rw [rootParams, rootParams, sliceBasisSites_sliceBasisSignedPerm,
    sliceBasisSites_sliceBasisSignedPerm, sliceBasisPoints_sliceBasisSignedPerm,
    sliceBasisPoints_sliceBasisSignedPerm, ← hG, ← prodMap_image_product, image_biUnion]
  simp only [Prod.map_fst, Prod.map_snd, hpath]
  rw [← biUnion_image, ← image_union, ← image_union]
  exact paramCubesMeeting_image_blockSymm_smul (by rw [mul_assoc, hN]) r a _

/-- **The weakened covariance root is covariant** (MBM1.tex:1322–1331: "Hence [...]
`C_k^{1/2}(s)` [is covariant] under coordinate sign changes and `LM` translations, with the
parameters transformed as well"): for a sign change `r`, the corner translation `a` and signs `t`
of the basis of `ker τ_0` under the sign change (they exist for MBM1's basis:
`IsReflectionEigenbasis.exists_signs`), on an odd torus (`L`, `M`, `K` odd),
`C^{1/2}(s)(Π Υ, Π Υ') = σ(Π Υ) σ(Π Υ') C^{1/2}(s ∘ g)(Υ, Υ')`, `Π = sliceBasisSignedPerm` the
signed permutation of the basis under `G = blockSymm (L M) r a`, `σ` its signs. -/
theorem weakenedSliceCovarianceRoot_sliceBasisSignedPerm [Fintype κ] (hN : M * K = N)
    (hL : Odd L) (hM : Odd M) (hK : Odd K) {r : SignedPerm ι} (hr : r.right = 1) (a : ι → ℤ)
    (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)))
    (s : (ι → ZMod K) → ℂ) (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedSliceCovarianceRoot L M K k b s
        ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ)
        ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ') =
      (((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℂ) *
        (((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm N hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ') : ℤ) : ℂ) *
        weakenedSliceCovarianceRoot L M K k b (fun x ↦ s (blockSymm 1 r a • x)) Υ Υ' := by
  classical
  simp only [weakenedSliceCovarianceRoot]
  rw [SignedPerm.apply_right_right_of_commute_toMatrix
      (commute_sliceBasisSignedPerm_sliceCovarianceRoot hL hr _ b t ht k),
    rootParams_sliceBasisSignedPerm hN hL hM hK hr a t,
    prod_image fun x _ y _ h ↦ MulAction.injective (blockSymm 1 r a) h]
  push_cast
  ring

end RootCovariance

end LatticeGauge.Abelian
