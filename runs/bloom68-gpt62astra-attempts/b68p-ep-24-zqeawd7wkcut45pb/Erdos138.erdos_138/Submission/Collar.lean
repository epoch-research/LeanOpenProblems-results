import Submission.Trace

/-!
# A dyadic collar for progressions crossing the cut at zero

At scale `l` use a mesh of `4*k` subdivisions of `[0, 2⁻ˡ]`, together with
its reflection at `1/2`. For a nonzero step `v`, choose the scale at which
`2^l * (k*|v|)` first reaches `1/2`. The mesh then covers the entire collar
of width `k*|v|` and its spacing is at most `|v|/2`.

If the affine lift crosses an integer, every lift is in the collar of that
same integer. Distinct points on the same side have a mesh cut strictly between
their representatives; opposite sides are distinguished by the cut at `1/2`.
-/

namespace E138

private noncomputable def collarGrid (k L : ℕ) : Finset ℝ :=
  ((Finset.range (L + 1)) ×ˢ (Finset.range (4 * k + 1))).image fun p =>
    (p.2 : ℝ) / (4 * (k : ℝ) * 2 ^ p.1)

/-- Dyadic meshes at the two ends of the unit interval, plus the midpoint cut. -/
noncomputable def collarCuts (k L : ℕ) : Finset ℝ :=
  insert (1 / 2) (collarGrid k L ∪ (collarGrid k L).image (fun c => 1 - c))

/-- There are only linearly many cuts in each of the two parameters. -/
theorem collarCuts_card_le_mesh (k L : ℕ) :
    (collarCuts k L).card ≤ 2 * ((L + 1) * (4 * k + 1)) + 1 := by
  have hg : (collarGrid k L).card ≤ (L + 1) * (4 * k + 1) := by
    unfold collarGrid
    calc
      _ ≤ ((Finset.range (L + 1)) ×ˢ (Finset.range (4 * k + 1))).card := Finset.card_image_le
      _ = _ := by simp
  have hr : ((collarGrid k L).image (fun c => 1 - c)).card ≤ (collarGrid k L).card :=
    Finset.card_image_le
  unfold collarCuts
  exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_union_le ..).trans
    (by omega)))

/-- The polynomial certificate budget. -/
theorem collarCuts_card_le (k L : ℕ) :
    (collarCuts k L).card ≤ 100 * (k + 1) ^ 2 * (L + 1) ^ 2 := by
  apply (collarCuts_card_le_mesh k L).trans
  ring_nf
  omega

private lemma dyadic_scale {d : ℝ} (hd : d ≤ 1) (L : ℕ)
    (hL : 1 / 2 ≤ (2 : ℝ) ^ L * d) :
    ∃ l ≤ L, 1 / 2 ≤ (2 : ℝ) ^ l * d ∧ (2 : ℝ) ^ l * d ≤ 1 := by
  induction L with
  | zero => exact ⟨0, le_rfl, hL, by simpa using hd⟩
  | succ L ih =>
    by_cases h : 1 / 2 ≤ (2 : ℝ) ^ L * d
    · obtain ⟨l, hl, hs⟩ := ih h
      exact ⟨l, Nat.le_succ_of_le hl, hs⟩
    · refine ⟨L + 1, le_rfl, hL, ?_⟩
      rw [pow_succ]
      linarith only [lt_of_not_ge h]

/-- One scale covers `[0,k*s]` and has at least two mesh spacings per step `s`.
Rounding the smaller distance *up strictly* works even at a mesh point. -/
private lemma grid_between {k L : ℕ} {s : ℝ} (hk : 1 ≤ k)
    (hslow : (k : ℝ) * s ≤ 1 / 8) (hstep : 1 ≤ (2 : ℝ) ^ L * s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ (k : ℝ) * s) (hab : s ≤ b - a) :
    ∃ c ∈ collarGrid k L, a < c ∧ c < b := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hreach : 1 / 2 ≤ (2 : ℝ) ^ L * ((k : ℝ) * s) := calc
    1 / 2 ≤ 1 := by norm_num
    _ ≤ (k : ℝ) * ((2 : ℝ) ^ L * s) := one_le_mul_of_one_le_of_one_le hk₁ hstep
    _ = _ := by ring
  obtain ⟨l, hl, hlo, hhi⟩ := dyadic_scale (by linarith only [hslow]) L hreach
  let M := 4 * (k : ℝ) * 2 ^ l
  have hM : 0 < M := by dsimp [M]; positivity
  have hgap : 2 ≤ M * s := by dsimp only [M]; linarith only [hlo]
  have hcap : M * b ≤ 4 * (k : ℝ) := calc
    M * b ≤ M * ((k : ℝ) * s) := mul_le_mul_of_nonneg_left hb hM.le
    _ = (4 * (k : ℝ)) * ((2 : ℝ) ^ l * ((k : ℝ) * s)) := by dsimp only [M]; ring
    _ ≤ 4 * (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 4 * (k : ℝ))
  let j := ⌊M * a⌋₊ + 1
  have ha' : M * a < (j : ℝ) := by simpa only [j, Nat.cast_succ] using Nat.lt_floor_add_one (M * a)
  have hb' : (j : ℝ) < M * b := by
    dsimp only [j]; rw [Nat.cast_succ]
    linarith only [Nat.floor_le (mul_nonneg hM.le ha), hgap, mul_le_mul_of_nonneg_left hab hM.le]
  have hj : j ≤ 4 * k := by exact_mod_cast hb'.le.trans hcap
  refine ⟨(j : ℝ) / M, ?_, (lt_div_iff₀ hM).mpr (by linarith only [ha']),
    (div_lt_iff₀ hM).mpr (by linarith only [hb'])⟩
  exact Finset.mem_image.mpr ⟨(l, j), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩

private lemma tag_ne_of_cut {C : Finset ℝ} {x y c : ℝ} (hc : c ∈ C)
    (hx : Int.fract x < c) (hy : c ≤ Int.fract y) : cutTag C x ≠ cutTag C y := by
  intro h
  have hm : c ∈ cutTag C y := Finset.mem_filter.mpr ⟨hc, hy⟩
  rw [← h] at hm
  exact hx.not_ge (Finset.mem_filter.mp hm).2

/-- In signed coordinates around an integer, opposite signs are told apart by the
midpoint. For equal signs, apply the same strict separator to (unsigned) distances. -/
private lemma collar_tag_ne {k L : ℕ} {s d : ℝ} (hs : 0 < s) (hd : d ≤ 1 / 8)
    (mesh : ∀ {a b : ℝ}, 0 ≤ a → b ≤ d → s ≤ b - a → ∃ c ∈ collarGrid k L, a < c ∧ c < b)
    {t u : ℝ} (ht : -d ≤ t) (hu : u ≤ d) (hgap : s ≤ u - t) :
    cutTag (collarCuts k L) t ≠ cutTag (collarCuts k L) u := by
  have pos_repr {w : ℝ} (h : 0 ≤ w) (h' : w ≤ d) : Int.fract w = w :=
    Int.fract_eq_self.mpr ⟨h, by linarith⟩
  have neg_repr {w : ℝ} (h : -d ≤ w) (h' : w < 0) : Int.fract w = w + 1 := by
    rw [← Int.fract_add_one w]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have htu : t < u := by linarith
  by_cases hp : 0 ≤ t
  · obtain ⟨c, hc, htc, hcu⟩ := mesh hp hu hgap
    apply tag_ne_of_cut (c := c) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc))
    · rwa [pos_repr hp (htu.le.trans hu)]
    · simpa only [pos_repr (hp.trans htu.le) hu] using hcu.le
  by_cases hn : u < 0
  · obtain ⟨c, hc, huc, hct⟩ := mesh (neg_nonneg.mpr hn.le) (by linarith : -t ≤ d)
      (by linarith : s ≤ -t - -u)
    apply tag_ne_of_cut (c := 1 - c) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    · rw [neg_repr ht (htu.trans hn)]; linarith
    · rw [neg_repr (ht.trans htu.le) hn]; linarith
  · apply Ne.symm (tag_ne_of_cut (c := 1 / 2) (Finset.mem_insert_self ..) ?_ ?_)
    · rw [pos_repr (le_of_not_gt hn) hu]; linarith
    · rw [neg_repr ht (lt_of_not_ge hp)]; linarith

/-- If a set of diameter at most `d` meets both `[0,1)` and its complement,
all its points are within `d` of the *same* endpoint of `[0,1)`. -/
private lemma common_collar {ι : Type*} {u : ι → ℝ} {d : ℝ}
    (diam : ∀ i j, |u i - u j| ≤ d) {a b : ι}
    (ha : 0 ≤ u a ∧ u a < 1) (hb : ¬(0 ≤ u b ∧ u b < 1)) :
    ∃ q : ℤ, ∀ i, |u i - (q : ℝ)| ≤ d := by
  by_cases h : u b < 0
  · refine ⟨0, fun i => ?_⟩
    rw [Int.cast_zero, sub_zero, abs_le]
    exact ⟨by linarith only [(abs_le.mp (diam i a)).1, ha.1],
      by linarith only [(abs_le.mp (diam i b)).2, h]⟩
  · have h' : 1 ≤ u b := le_of_not_gt (fun h' => hb ⟨le_of_not_gt h, h'⟩)
    refine ⟨1, fun i => ?_⟩
    rw [Int.cast_one, abs_le]
    exact ⟨by linarith only [(abs_le.mp (diam i b)).1, h'],
      by linarith only [(abs_le.mp (diam i a)).2, ha.2]⟩

/-- Either the lift starting at `Int.fract x` is valid throughout, or the collar
tags are injective on the **whole** progression. There is no grid assumption on
`x`: only a nonzero step needs to be resolved at dyadic depth `L`. -/
theorem collarCuts_dichotomy_of_step {k L : ℕ} {x b v : ℝ} {z : ℤ}
    (hb : b = v + (z : ℝ)) (hslow : (k : ℝ) * |v| ≤ 1 / 8)
    (hmin : v ≠ 0 → 1 ≤ (2 : ℝ) ^ L * |v|) :
    (∀ i : Fin k, Int.fract (x + (i.val : ℝ) * b) = Int.fract x + (i.val : ℝ) * v) ∨
      Function.Injective (fun i : Fin k => cutTag (collarCuts k L) (x + (i.val : ℝ) * b)) := by
  let u (i : Fin k) := Int.fract x + (i.val : ℝ) * v
  have repr (i : Fin k) : Int.fract (x + (i.val : ℝ) * b) = Int.fract (u i) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊x⌋ + (i.val : ℤ) * z, ?_⟩
    simp only [u, hb, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  by_cases hall : ∀ i, 0 ≤ u i ∧ u i < 1
  · exact Or.inl fun i => (repr i).trans (Int.fract_eq_self.mpr (hall i))
  right
  obtain ⟨j, hj⟩ := not_forall.mp hall
  have hk : 1 ≤ k := by have := j.isLt; omega
  have hv : v ≠ 0 := by
    rintro rfl
    exact hj (by simpa only [u, mul_zero, add_zero] using And.intro (Int.fract_nonneg x) (Int.fract_lt_one x))
  have diff (i j : Fin k) : |u i - u j| = |(i.val : ℝ) - j.val| * |v| := by
    rw [← abs_mul]
    congr 1
    dsimp only [u]; ring
  have diam (i j : Fin k) : |u i - u j| ≤ (k : ℝ) * |v| := by
    rw [diff]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have upper (p : Fin k) : (p.val : ℝ) ≤ k := Nat.cast_le.mpr p.isLt.le
    exact abs_le.mpr ⟨by linarith only [upper j, Nat.cast_nonneg (α := ℝ) i.val],
      by linarith only [upper i, Nat.cast_nonneg (α := ℝ) j.val]⟩
  let a : Fin k := ⟨0, hk⟩
  have ha : 0 ≤ u a ∧ u a < 1 := by simp [u, a, Int.fract_lt_one]
  obtain ⟨q, hq⟩ := common_collar diam ha hj
  let t (i : Fin k) := u i - (q : ℝ)
  have tag (i : Fin k) : cutTag (collarCuts k L) (x + (i.val : ℝ) * b) =
      cutTag (collarCuts k L) (t i) := by
    simp only [cutTag, t, Int.fract_sub_intCast, repr]
  have separate {i j : Fin k} (h : |v| ≤ t j - t i) :
      cutTag (collarCuts k L) (t i) ≠ cutTag (collarCuts k L) (t j) :=
    collar_tag_ne (abs_pos.mpr hv) hslow (grid_between hk hslow (hmin hv))
      (abs_le.mp (hq i)).1 (abs_le.mp (hq j)).2 h
  intro i j he
  simp only [tag] at he
  by_contra hij
  have hz : (i.val : ℤ) ≠ (j.val : ℤ) := by exact_mod_cast Fin.val_injective.ne hij
  have h₁ : (1 : ℝ) ≤ |(i.val : ℝ) - j.val| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz)
  have gap : |v| ≤ |t i - t j| := by
    dsimp only [t]
    rw [sub_sub_sub_cancel_right, diff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (abs_nonneg v)
  rcases le_abs.mp gap with h | h
  · exact separate h he.symm
  · rw [neg_sub] at h
    exact separate h he

/-- The first two dyadic samples already put the drift on the same grid. -/
private lemma step_bound_of_grid {k L : ℕ} {x b v : ℝ} {z : ℤ} (hk : 2 ≤ k)
    (hb : b = v + (z : ℝ))
    (hgrid : ∀ i : Fin k, ∃ p : ℤ, (2 : ℝ) ^ L * (x + (i.val : ℝ) * b) = p)
    (hv : v ≠ 0) : 1 ≤ (2 : ℝ) ^ L * |v| := by
  obtain ⟨p, hp⟩ := hgrid ⟨0, by omega⟩
  obtain ⟨r, hr⟩ := hgrid ⟨1, by omega⟩
  simp only [Nat.cast_zero, zero_mul, add_zero] at hp
  simp only [Nat.cast_one, one_mul, hb] at hr
  let n : ℤ := r - p - 2 ^ L * z
  have he : (2 : ℝ) ^ L * v = (n : ℝ) := by
    simp only [n, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linear_combination hr - hp
  have hn : n ≠ 0 := by
    intro h
    exact (mul_ne_zero (by positivity : (2 : ℝ) ^ L ≠ 0) hv) (by simpa only [h, Int.cast_zero] using he)
  have hone : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simpa only [← he, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) L)] using hone

/-- Dyadic samples give either an unwrapped lift or globally injective collar tags. -/
theorem collarCuts_dichotomy {k L : ℕ} (hk : 2 ≤ k) {x b v : ℝ} {z : ℤ}
    (hb : b = v + (z : ℝ)) (hslow : (k : ℝ) * |v| ≤ 1 / 8)
    (hgrid : ∀ i : Fin k, ∃ p : ℤ, (2 : ℝ) ^ L * (x + (i.val : ℝ) * b) = p) :
    (∀ i : Fin k, Int.fract (x + (i.val : ℝ) * b) = Int.fract x + (i.val : ℝ) * v) ∨
      Function.Injective (fun i : Fin k => cutTag (collarCuts k L) (x + (i.val : ℝ) * b)) :=
  collarCuts_dichotomy_of_step hb hslow (step_bound_of_grid hk hb hgrid)

/-- A single polynomial-size cut set certifies all the indicated dyadic progressions.
In the crossing case one can take `start = 0` and `len = k`. -/
theorem exists_cutCrossing_certificate (k L : ℕ) (hk : 2 ≤ k) :
    ∃ C : Finset ℝ, C.card ≤ 100 * (k + 1) ^ 2 * (L + 1) ^ 2 ∧
      ∀ (x b v : ℝ) (z : ℤ), b = v + (z : ℝ) → (k : ℝ) * |v| ≤ 1 / 8 →
        (∀ i : Fin k, ∃ p : ℤ, (2 : ℝ) ^ L * (x + (i.val : ℝ) * b) = p) →
        (∀ i : Fin k, Int.fract (x + (i.val : ℝ) * b) = Int.fract x + (i.val : ℝ) * v) ∨
          ∃ start len : ℕ, start + len ≤ k ∧ k ≤ 2 * len ∧
            Function.Injective (fun i : Fin len => cutTag C (x + ((start + i.val : ℕ) : ℝ) * b)) := by
  refine ⟨collarCuts k L, collarCuts_card_le k L, ?_⟩
  intro x b v z hb hslow hgrid
  rcases collarCuts_dichotomy hk hb hslow hgrid with lift | inj
  · exact Or.inl lift
  · exact Or.inr ⟨0, k, by omega, by omega, by simpa only [Nat.zero_add] using inj⟩

end E138
