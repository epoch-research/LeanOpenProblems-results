import Submission.DesignBase

/-!
# Periodic extension between cyclic groups

Repeat the design of period `m` on the interval `[0,D)` and append the period
index to each color. For target `r` the sum of representatives is either
`r.val` or `r.val + D`. We count the two resulting intervals separately.
-/

namespace Erdos66
open Finset

namespace Period
noncomputable section

variable {m D : ℕ} [NeZero D]

/-- Offsets in an interval of length `n` starting at `a`, selected modulo `m`. -/
private def cut (S : Finset (ZMod m)) (a n : ℕ) : Finset ℕ :=
  (range n).filter fun i ↦ (↑(a + i) : ZMod m) ∈ S

private lemma card_cut_mul [NeZero m] (S : Finset (ZMod m)) (a q : ℕ) :
    #(cut S a (q * m)) = q * #S := by
  calc
    _ = #(S ×ˢ range q) := by
      apply card_equiv ((Nat.residueClassesEquiv m).trans
        (Equiv.prodCongr (Equiv.addLeft (a : ZMod m)) (Equiv.refl ℕ)))
      intro i
      change i ∈ cut S a (q * m) ↔ ((a : ZMod m) + ↑i, i / m) ∈ S ×ˢ range q
      simp only [cut, mem_filter, mem_range, mem_product, Nat.cast_add,
        Nat.div_lt_iff_lt_mul (NeZero.pos m), and_comm]
    _ = _ := by rw [card_product, card_range, Nat.mul_comm]

private lemma card_cut [NeZero m] (S : Finset (ZMod m)) (a n : ℕ) :
    n / m * #S ≤ #(cut S a n) ∧ #(cut S a n) ≤ (n / m + 1) * #S := by
  have mono : Monotone (fun k ↦ #(cut S a k)) := by
    intro i j h
    exact card_le_card (filter_subset_filter _ (range_mono h))
  rw [← card_cut_mul S a, ← card_cut_mul S a]
  exact ⟨mono (Nat.div_mul_le_self n m),
    mono (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ n (NeZero.pos m)).le)⟩

/-- Transfer an interval of representatives in `ZMod D` to offsets in `ℕ`. -/
private lemma card_interval (V : Finset (ZMod D)) (S : Finset (ZMod m))
    (a b : ℕ) (hb : b ≤ D)
    (hV : ∀ x, x ∈ V ↔ a ≤ x.val ∧ x.val < b ∧ (x.val : ZMod m) ∈ S) :
    #V = #(cut S a (b - a)) := by
  refine card_nbij' (fun x ↦ x.val - a) (fun i ↦ ↑(a + i)) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only
    obtain ⟨ha, hxb, hS⟩ := (hV x).mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le ha]⟩
  · intro i hi
    obtain ⟨hi, hS⟩ := mem_filter.mp hi
    have hib : a + i < b := by have := mem_range.mp hi; omega
    rw [mem_coe, hV, ZMod.val_natCast_of_lt (hib.trans_le hb)]
    exact ⟨Nat.le_add_right .., hib, hS⟩
  · intro x hx
    dsimp only
    rw [Nat.add_sub_of_le ((hV x).mp hx).1, ZMod.natCast_zmod_val]
  · intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    dsimp only
    rw [ZMod.val_natCast_of_lt (show a + i < D by omega), Nat.add_sub_cancel_left]

private def extend (D : ℕ) [NeZero D] (S : Finset (ZMod m)) : Finset (ZMod D) :=
  univ.filter fun x ↦ (x.val : ZMod m) ∈ S

private lemma mem_extend {S : Finset (ZMod m)} {x : ZMod D} :
    x ∈ extend D S ↔ (x.val : ZMod m) ∈ S := by simp [extend]

private lemma card_extend [NeZero m] (S : Finset (ZMod m)) :
    D / m * #S ≤ #(extend D S) ∧ #(extend D S) ≤ (D / m + 1) * #S := by
  rw [card_interval (extend D S) S 0 D le_rfl (fun x ↦ by simp [mem_extend, x.val_lt])]
  exact card_cut S 0 D

private def label (c : ZMod m → ℕ) (x : ZMod D) : ℕ :=
  Nat.pair (c x.val) (x.val / m)

private lemma card_labels (S : Finset (ZMod m)) (c : ZMod m → ℕ) :
    #((extend D S).image (label c)) ≤ #(S.image c) * (D / m + 1) := by
  calc
    _ ≤ #(((S.image c) ×ˢ range (D / m + 1)).image (fun p ↦ Nat.pair p.1 p.2)) := by
      apply card_le_card
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      refine mem_image.mpr ⟨(c x.val, x.val / m), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact mem_image_of_mem c (mem_extend.mp hx)
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le))
    _ ≤ _ := card_image_le.trans (by rw [card_product, card_range])

/-- The base target for a representation of `r` with first summand `x`. -/
private def target (m : ℕ) (r x : ZMod D) : ZMod m :=
  ↑(x.val + (r - x).val)

omit [NeZero D] in
private lemma target_sub (r x : ZMod D) :
    target m r x - ↑x.val = ↑(r - x).val := by
  rw [target, Nat.cast_add, add_sub_cancel_left]

private lemma sum_val (r x : ZMod D) :
    x.val + (r - x).val = if x.val ≤ r.val then r.val else r.val + D := by
  split
  · rename_i h
    rw [ZMod.val_sub h, Nat.add_sub_of_le h]
  · rename_i h
    have hle : D ≤ x.val + (r - x).val := by
      by_contra! hlt
      have he := ZMod.val_add_of_lt hlt
      rw [add_sub_cancel] at he
      omega
    rw [ZMod.val_add_val_of_le hle, add_sub_cancel]

/-- Lift a family of sets of first summands (e.g., all or just bad representations). -/
private def lifted (F : ZMod m → Finset (ZMod m)) (r : ZMod D) : Finset (ZMod D) :=
  univ.filter fun x ↦ (x.val : ZMod m) ∈ F (target m r x)

private lemma mem_lifted {F : ZMod m → Finset (ZMod m)} {r x : ZMod D} :
    x ∈ lifted F r ↔ (x.val : ZMod m) ∈ F (target m r x) := by simp [lifted]

private lemma reps_eq (S : Finset (ZMod m)) (r : ZMod D) :
    reps (extend D S) r = lifted (reps S) r := by
  ext x
  simp only [mem_reps, mem_extend, mem_lifted, target_sub]

private lemma card_lifted (F : ZMod m → Finset (ZMod m)) (r : ZMod D) :
    #(lifted F r) = #(cut (F r.val) 0 (r.val + 1)) +
      #(cut (F (↑(r.val + D))) (r.val + 1) (D - (r.val + 1))) := by
  rw [← card_filter_add_card_filter_not (s := lifted F r) (fun x ↦ x.val ≤ r.val)]
  congr 1
  · apply card_interval _ _ 0 (r.val + 1) r.val_lt
    intro x
    by_cases h : x.val ≤ r.val <;> simp [mem_lifted, target, sum_val, h]
  · apply card_interval _ _ (r.val + 1) D le_rfl
    intro x
    by_cases h : x.val ≤ r.val
    · simp [not_lt.mpr h]
    · simp [mem_lifted, target, sum_val, h, x.val_lt, not_le.mp h]

private lemma div_bounds [NeZero m] (a b : ℕ) :
    a / m + b / m ≤ (a + b) / m ∧ (a + b) / m ≤ a / m + b / m + 1 := by
  rw [Nat.add_div (NeZero.pos m)]
  split <;> omega

/-- At most one extra period from each of the two intervals. -/
private lemma lifted_hi [NeZero m] {F : ZMod m → Finset (ZMod m)} {A : ℕ}
    (hf : ∀ t, #(F t) ≤ A) (r : ZMod D) : #(lifted F r) ≤ (D / m + 2) * A := by
  have part (t : ZMod m) (a n : ℕ) : #(cut (F t) a n) ≤ (n / m + 1) * A :=
    (card_cut (F t) a n).2.trans (Nat.mul_le_mul_left _ (hf t))
  have h := div_bounds (m := m) (r.val + 1) (D - (r.val + 1))
  rw [Nat.add_sub_of_le (show r.val + 1 ≤ D from r.val_lt)] at h
  rw [card_lifted]
  refine (Nat.add_le_add (part _ _ _) (part _ _ _)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The numbers of complete periods add up to at least `D / m - 1`. -/
private lemma lifted_lo [NeZero m] {F : ZMod m → Finset (ZMod m)} {g e : ℕ}
    (hf : ∀ t, g ≤ #(F t) + e) (r : ZMod D) :
    D / m * g ≤ #(lifted F r) + (D / m * e + g) := by
  have part (t : ZMod m) (a n : ℕ) : n / m * g ≤ #(cut (F t) a n) + n / m * e := by
    calc
      _ ≤ n / m * (#(F t) + e) := Nat.mul_le_mul_left _ (hf t)
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right (card_cut _ _ _).1 _
  have h := div_bounds (m := m) (r.val + 1) (D - (r.val + 1))
  rw [Nat.add_sub_of_le (show r.val + 1 ≤ D from r.val_lt)] at h
  have he := Nat.mul_le_mul_right e h.1
  have hg := Nat.mul_le_mul_right g h.2
  rw [Nat.add_mul] at he
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hg
  have h₁ := part r.val 0 (r.val + 1)
  have h₂ := part (↑(r.val + D)) (r.val + 1) (D - (r.val + 1))
  rw [card_lifted]
  omega

variable [NeZero m] {S : Finset (ZMod m)} {c : ZMod m → ℕ}

private lemma label_inj {x y : ZMod D} (h : label c x = label c y)
    (hxy : (x.val : ZMod m) = ↑y.val) : x = y := by
  apply ZMod.val_injective D
  apply (Nat.residueClassesEquiv m).injective
  exact Prod.ext hxy (Nat.pair_eq_pair.mp h).2

/-- A pair of colors fixes both period indices. The two possible integer sums are
`D` apart, but changing within those periods changes the sum by less than `2*m`. -/
private lemma target_eq (hD : 3 * m ≤ D) {r x y : ZMod D}
    (h : label c x = label c y) (k : label c (r - x) = label c (r - y)) :
    target m r x = target m r y := by
  have near {u v : ZMod D} (he : label c u = label c v) :
      u.val < v.val + m ∧ v.val < u.val + m := by
    have hq : u.val / m = v.val / m := (Nat.pair_eq_pair.mp he).2
    have hu := Nat.div_add_mod u.val m
    rw [hq] at hu
    have hv := Nat.div_add_mod v.val m
    have h₁ := Nat.mod_lt u.val (NeZero.pos m)
    have h₂ := Nat.mod_lt v.val (NeZero.pos m)
    omega
  have h₁ := near h
  have h₂ := near k
  have sx := sum_val r x
  have sy := sum_val r y
  unfold target
  congr 1
  split_ifs at sx sy <;> omega

private lemma project (hD : 3 * m ≤ D) {r x y : ZMod D}
    (hy : y ∈ reps (extend D S) r) (h : label c y = label c x)
    (k : label c (r - y) = label c (r - x)) :
    (y.val : ZMod m) ∈ fiber S c (target m r x) (c x.val) (c (r - x).val) := by
  rw [reps_eq, mem_lifted] at hy
  rw [← target_eq hD h k, mem_fiber, target_sub]
  exact ⟨hy, (Nat.pair_eq_pair.mp h).1, (Nat.pair_eq_pair.mp k).1⟩

private lemma bad_subset (hD : 3 * m ≤ D) (r : ZMod D) :
    bad (extend D S) (label c) r ⊆ lifted (bad S c) r := by
  intro x hx
  obtain ⟨hx, y, hy, hne, h, k⟩ := mem_bad.mp hx
  rw [reps_eq, mem_lifted] at hx
  obtain ⟨hy', h', k'⟩ := mem_fiber.mp (project hD hy h k)
  rw [mem_lifted, mem_bad]
  refine ⟨hx, ↑y.val, hy', fun hv ↦ hne (label_inj h hv), h', ?_⟩
  rwa [target_sub]

private lemma mult (hD : 3 * m ≤ D) {g e b : ℕ} (hr : Regular S c g e b)
    (r : ZMod D) (i j : ℕ) : #(fiber (extend D S) (label c) r i j) ≤ 2 := by
  by_cases h : (fiber (extend D S) (label c) r i j).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨_, hxi, hxj⟩ := mem_fiber.mp hx
    refine le_trans ?_ (hr.mult (target m r x) (c x.val) (c (r - x).val))
    apply card_le_card_of_injOn (fun y : ZMod D ↦ (y.val : ZMod m))
    · intro y hy
      obtain ⟨hy, hyi, hyj⟩ := mem_fiber.mp hy
      exact project hD hy (hyi.trans hxi.symm) (hyj.trans hxj.symm)
    · intro y hy z hz hv
      exact label_inj ((mem_fiber.mp hy).2.1.trans (mem_fiber.mp hz).2.1.symm) hv
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Period

open Period in
/-- Repeat the base design of period `m` up to length `D`, including the final
partial period. Two potentially partial periods suffice for the error in each
representation count, and the bound on color-pair multiplicity is unchanged. -/
theorem cyclic_period {m D : ℕ} [NeZero m] [NeZero D] (hD : 3 * m ≤ D)
    {S : Finset (ZMod m)} {c : ZMod m → ℕ} {g e b : ℕ} (hr : Regular S c g e b) :
    ∃ (T : Finset (ZMod D)) (l : ZMod D → ℕ),
      (D / m) * S.card ≤ T.card ∧ T.card ≤ (D / m + 1) * S.card ∧
      (T.image l).card ≤ (S.image c).card * (D / m + 1) ∧
      Regular T l (g * (D / m)) (e * (D / m) + 2 * (g + e)) ((D / m + 2) * b) := by
  refine ⟨extend D S, label c, (card_extend S).1, (card_extend S).2, card_labels S c,
    ⟨?_, ?_, ?_, mult hD hr⟩⟩
  · intro r
    rw [reps_eq, Nat.mul_comm g, Nat.mul_comm e]
    exact (lifted_lo hr.lo r).trans (by omega)
  · intro r
    rw [reps_eq]
    exact (lifted_hi hr.hi r).trans (le_of_eq (by ring))
  · intro r
    exact (card_le_card (bad_subset hD r)).trans (lifted_hi hr.exc r)

end Erdos66
