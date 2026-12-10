import Submission.E101.Sweep.Events

/-! A lexicographic sweep of the distinct vertices of the dual trajectories. -/
namespace E101.Sweep
open Finset
open scoped Classical
noncomputable section

variable {X : Type*}

private def height (a b : X → ℝ) (t : ℝ) (x : X) : ℝ := a x * t + b x

/-- At time `t`, equal heights that have already been passed are ordered by
increasing slope, and the remaining equal heights by decreasing slope. -/
private def levelKey (a b : X → ℝ) (t : ℝ) (passed : ℝ → Prop) (x : X) : ℝ ×ₗ ℝ :=
  let h := height a b t x
  toLex (h, if passed h then a x else -a x)

private theorem levelKey_injective (a b : X → ℝ) (ha : Function.Injective a)
    (t : ℝ) (passed : ℝ → Prop) : Function.Injective (levelKey a b t passed) := by
  intro x y h
  have he := congrArg Prod.fst (toLex.injective h)
  have hs := congrArg Prod.snd (toLex.injective h)
  change height a b t x = height a b t y at he
  change (if passed (height a b t x) then a x else -a x) =
    (if passed (height a b t y) then a y else -a y) at hs
  rw [he] at hs
  split at hs
  · exact ha hs
  · exact ha (neg_inj.mp hs)

/-- For increasing slopes, the first mark precedes the second exactly when
this pair's crossing has already been passed. -/
private theorem levelKey_test (a b : X → ℝ) (t : ℝ) (passed : ℝ → Prop)
    {x y : X} (hxy : a x < a y) :
    levelKey a b t passed x < levelKey a b t passed y ↔
      (vertex a b x y).1 < t ∨ (vertex a b x y).1 = t ∧ passed (vertex a b x y).2 := by
  let w := vertex a b x y
  change _ ↔ w.1 < t ∨ w.1 = t ∧ passed w.2
  have hv : w.1 * (a x - a y) = b y - b x := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne)
  have hd : height a b t y - height a b t x = (a y - a x) * (t - w.1) := by
    unfold height
    linear_combination -hv
  simp only [levelKey, Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy w.1 t with h | h | h
  · have hh : height a b t x < height a b t y := by
      rw [← sub_pos, hd]
      exact mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)
    exact iff_of_true (Or.inl hh) (Or.inl h)
  · subst t
    have h0 : height a b w.1 y = height a b w.1 x := by
      apply sub_eq_zero.mp
      simpa only [sub_self, mul_zero] using hd
    have hx : height a b w.1 x = w.2 := rfl
    by_cases hp : passed w.2
    · simp [h0, hx, hp, hxy]
    · simp [h0, hx, hp, hxy.not_gt]
  · have hh : height a b t y < height a b t x := by
      apply sub_neg.mp
      rw [hd]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr h)
    exact iff_of_false (not_or.mpr ⟨hh.not_gt, fun he => hh.ne' he.1⟩)
      (not_or.mpr ⟨h.not_gt, fun he => h.ne' he.1⟩)

private abbrev preKey (a b : X → ℝ) (v : ℝ × ℝ) := levelKey a b v.1 (· < v.2)
private abbrev postKey (a b : X → ℝ) (v : ℝ × ℝ) := levelKey a b v.1 (· ≤ v.2)

private theorem preKey_test (a b : X → ℝ) (v : ℝ × ℝ) {x y : X} (hxy : a x < a y) :
    preKey a b v x < preKey a b v y ↔ toLex (vertex a b x y) < toLex v :=
  (levelKey_test a b v.1 (· < v.2) hxy).trans Prod.Lex.toLex_lt_toLex.symm

private theorem postKey_test (a b : X → ℝ) (v : ℝ × ℝ) {x y : X} (hxy : a x < a y) :
    postKey a b v x < postKey a b v y ↔ toLex (vertex a b x y) ≤ toLex v :=
  (levelKey_test a b v.1 (· ≤ v.2) hxy).trans Prod.Lex.toLex_le_toLex.symm

/- Index the vertices in lexicographic order, not just in time order. -/
private def Ordered {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) : Prop :=
  ∀ i j : Fin s.card, toLex (e i).1 < toLex (e j).1 ↔ i < j

private theorem enumerate (s : Finset (ℝ × ℝ)) : ∃ e : Fin s.card ≃ s, Ordered e := by
  let ord : LinearOrder s := LinearOrder.lift' (fun w : s => toLex w.val)
    (toLex.injective.comp Subtype.val_injective)
  let o := Fintype.orderIsoFinOfCardEq s (Fintype.card_coe s)
  refine ⟨o.toEquiv, fun i j => ?_⟩
  exact @OrderIso.lt_iff_lt _ s _ ord.toPreorder o i j

private theorem ordered_le {s : Finset (ℝ × ℝ)} {e : Fin s.card ≃ s} (he : Ordered e)
    (i j : Fin s.card) : toLex (e i).1 ≤ toLex (e j).1 ↔ i ≤ j := by
  simpa only [not_lt] using not_congr (he j i)

private def eventAt {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) (k : ℕ) : ℝ × ℝ :=
  if h : k < s.card then (e ⟨k, h⟩).1 else (0, 0)

private theorem eventAt_eq {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) {k : ℕ} (hk : k < s.card) :
    eventAt e k = (e ⟨k, hk⟩).1 := dif_pos hk

/-- After the last vertex the increasing slope order is used. -/
private def stepKey {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) (a b : X → ℝ) (k : ℕ) : X → ℝ ×ₗ ℝ :=
  if k < s.card then preKey a b (eventAt e k) else fun x => toLex (0, a x)

private theorem stepKey_injective {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) (a b : X → ℝ)
    (ha : Function.Injective a) (k : ℕ) : Function.Injective (stepKey e a b k) := by
  unfold stepKey
  split
  · exact levelKey_injective a b ha _ _
  · intro x y h
    exact ha (congrArg Prod.snd (toLex.injective h))

private theorem stepKey_test {s : Finset (ℝ × ℝ)} (e : Fin s.card ≃ s) (he : Ordered e)
    (a b : X → ℝ) {x y : X} (hxy : a x < a y) (i : Fin s.card)
    (hi : (e i).1 = vertex a b x y) (k : ℕ) :
    stepKey e a b k x < stepKey e a b k y ↔ i.val < k := by
  by_cases hk : k < s.card
  · simp only [stepKey, if_pos hk, preKey_test a b _ hxy, eventAt_eq e hk, ← hi]
    exact he i ⟨k, hk⟩
  · have hik : i.val < k := lt_of_lt_of_le i.isLt (le_of_not_gt hk)
    simp [stepKey, hk, Prod.Lex.toLex_lt_toLex, hxy, hik]

private theorem extend_test {α : Type*} [LinearOrder α] {a : X → ℝ} {f g : X → α}
    (ha : Function.Injective a) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ {x y}, a x < a y → (f x < f y ↔ g x < g y)) (x y : X) : f x < f y ↔ g x < g y := by
  rcases lt_trichotomy (a x) (a y) with hxy | he | hyx
  · exact h hxy
  · simp [ha he]
  · have hn : x ≠ y := fun h => hyx.ne' (congrArg a h)
    simpa only [not_lt, le_iff_lt_or_eq, hf.ne hn, hg.ne hn, or_false] using not_congr (h hyx)

/-- The state at `k+1` has exactly the order given by the post-event key at
`k`. In particular this also works for equal times and for the final state. -/
private theorem next_compare [Fintype X] (a b : X → ℝ) (ha : Function.Injective a)
    (e : Fin (vertices a b).card ≃ ↥(vertices a b)) (he : Ordered e)
    {k : ℕ} (hk : k < (vertices a b).card) (x y : X) :
    stepKey e a b (k+1) x < stepKey e a b (k+1) y ↔
      postKey a b (eventAt e k) x < postKey a b (eventAt e k) y := by
  refine extend_test ha (stepKey_injective e a b ha _) (levelKey_injective a b ha _ _) ?_ x y
  intro u z huz
  let w : ↥(vertices a b) := ⟨vertex a b u z, vertex_mem a b (fun h => huz.ne (congrArg a h))⟩
  let i := e.symm w
  have hi : (e i).1 = vertex a b u z := congrArg Subtype.val (e.apply_symm_apply w)
  rw [stepKey_test e he a b huz i hi, postKey_test a b _ huz, eventAt_eq e hk, ← hi,
    ordered_le he i ⟨k, hk⟩]
  exact Nat.lt_succ_iff

section Ranks
variable [Fintype X] {α : Type*} [LinearOrder α]

private def preds (key : X → α) (x : X) : Finset X := univ.filter fun y => key y < key x
private abbrev keyRank (key : X → α) (x : X) := (preds key x).card

private theorem mem_preds {key : X → α} {x y : X} : y ∈ preds key x ↔ key y < key x := by
  simp [preds]

private theorem rank_congr {f g : X → α} {x : X} (h : ∀ y, f y < f x ↔ g y < g x) :
    keyRank f x = keyRank g x := by
  apply congrArg Finset.card
  exact Finset.ext fun y => mem_preds.trans ((h y).trans mem_preds.symm)

private theorem rank_increasing {key : X → α} {x y : X} (h : key x < key y) :
    keyRank key x < keyRank key y := by
  have sub : preds key x ⊆ preds key y := fun _ hz => mem_preds.mpr ((mem_preds.mp hz).trans h)
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x, mem_preds.mpr h, fun hx => lt_irrefl _ (mem_preds.mp hx)⟩)

private theorem rank_injective (key : X → α) (hk : Function.Injective key) :
    Function.Injective (keyRank key) := by
  intro x y he
  rcases lt_trichotomy (key x) (key y) with h | h | h
  · exact ((rank_increasing h).ne he).elim
  · exact hk h
  · exact ((rank_increasing h).ne he.symm).elim

private theorem rank_lt_card (key : X → α) (x : X) : keyRank key x < Fintype.card X := by
  have hs : preds key x ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨x, mem_univ _, fun hx => lt_irrefl _ (mem_preds.mp hx)⟩
  simpa only [card_univ] using card_lt_card hs

end Ranks

variable [Fintype X]

private def below (a b : X → ℝ) (v : ℝ × ℝ) : Finset X :=
  univ.filter fun x => height a b v.1 x < v.2

private theorem mem_below {a b : X → ℝ} {v : ℝ × ℝ} {x : X} :
    x ∈ below a b v ↔ height a b v.1 x < v.2 := by simp [below]

private theorem mem_hit_iff {a b : X → ℝ} {v : ℝ × ℝ} {x : X} :
    x ∈ hit a b v ↔ height a b v.1 x = v.2 := by simp [hit, height]

/-- Irrespective of the tie order, all the hits are ranked in the interval
starting at the number of strictly lower marks. -/
private theorem in_interval (a b : X → ℝ) (v : ℝ × ℝ) (passed : ℝ → Prop)
    (cap : (hit a b v).card ≤ 4) {x : X} (hx : x ∈ hit a b v) :
    (below a b v).card ≤ keyRank (levelKey a b v.1 passed) x ∧
    keyRank (levelKey a b v.1 passed) x < (below a b v).card + 4 := by
  let key := levelKey a b v.1 passed
  have he := mem_hit_iff.mp hx
  have lo : below a b v ⊆ preds key x := by
    intro y hy
    exact mem_preds.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((mem_below.mp hy).trans_eq he.symm)))
  have up : preds key x ⊆ below a b v ∪ hit a b v := by
    intro y hy
    rcases Prod.Lex.toLex_lt_toLex.mp (mem_preds.mp hy) with h | ⟨h, _⟩
    · exact mem_union_left _ (mem_below.mpr (h.trans_eq he))
    · exact mem_union_right _ (mem_hit_iff.mpr (h.trans he))
  have strict : preds key x ⊂ below a b v ∪ hit a b v := (ssubset_iff_of_subset up).mpr
    ⟨x, mem_union_right _ hx, fun hz => lt_irrefl _ (mem_preds.mp hz)⟩
  exact ⟨card_le_card lo, (card_lt_card strict).trans_le
    ((card_union_le _ _).trans (Nat.add_le_add_left cap _))⟩

private theorem nonhit_rank_eq (a b : X → ℝ) (v : ℝ × ℝ) {x : X} (hx : x ∉ hit a b v) :
    keyRank (postKey a b v) x = keyRank (preKey a b v) x := by
  have hne : height a b v.1 x ≠ v.2 := fun h => hx (mem_hit_iff.mpr h)
  apply rank_congr
  intro y
  simp only [postKey, preKey, levelKey, Prod.Lex.toLex_lt_toLex]
  by_cases h : height a b v.1 y = height a b v.1 x
  · simp only [h, le_iff_lt_or_eq, hne, or_false]
  · simp only [h, false_and, or_false]

private theorem vertices_card_le (a b : X → ℝ) : (vertices a b).card ≤ Fintype.card X ^ 2 := by
  calc
    (vertices a b).card ≤ (univ : Finset X).offDiag.card := card_image_le
    _ ≤ _ := by rw [offDiag_card, card_univ, pow_two]; exact Nat.sub_le _ _

/-- The lexicographic motion of the dual trajectories realizes a tape with
one block per distinct vertex. -/
theorem real_sweep (a b : X → ℝ) (ha : Function.Injective a)
    (cap : ∀ v ∈ vertices a b, (hit a b v).card ≤ 4) :
    ∃ T : Tape X, ∃ e : Fin T.len ≃ ↥(vertices a b),
      ∀ i : Fin T.len, T.block i.val = hit a b (e i).val := by
  obtain ⟨e, he⟩ := enumerate (vertices a b)
  let v := eventAt e
  have hcap {k : ℕ} (hk : k < (vertices a b).card) : (hit a b (v k)).card ≤ 4 := by
    apply cap
    rw [show v k = (e ⟨k, hk⟩).1 from eventAt_eq e hk]
    exact (e ⟨k, hk⟩).2
  have pre {k : ℕ} (hk : k < (vertices a b).card) : stepKey e a b k = preKey a b (v k) :=
    if_pos hk
  have post {k : ℕ} (hk : k < (vertices a b).card) (x : X) :
      keyRank (stepKey e a b (k+1)) x = keyRank (postKey a b (v k)) x :=
    rank_congr fun y => next_compare a b ha e he hk y x
  let D : Tape X :=
    { len := (vertices a b).card
      block := fun k => hit a b (v k)
      rank := fun k => keyRank (stepKey e a b k)
      left := fun k => (below a b (v k)).card
      inj := fun k _ => rank_injective _ (stepKey_injective e a b ha k)
      rank_lt := fun k _ => rank_lt_card _
      len_le := vertices_card_le a b
      block_le := fun _ hk => hcap hk
      still := by
        intro k hk x hx
        rw [post hk, pre hk]
        exact nonhit_rank_eq a b _ hx
      before := by
        intro k hk x hx
        rw [pre hk]
        exact in_interval a b _ _ (hcap hk) hx
      after := by
        intro k hk x hx
        rw [post hk]
        exact in_interval a b _ _ (hcap hk) hx }
  refine ⟨D, e, ?_⟩
  intro i
  change hit a b (eventAt e i.val) = hit a b (e i).val
  rw [eventAt_eq e i.isLt]

end
end E101.Sweep
