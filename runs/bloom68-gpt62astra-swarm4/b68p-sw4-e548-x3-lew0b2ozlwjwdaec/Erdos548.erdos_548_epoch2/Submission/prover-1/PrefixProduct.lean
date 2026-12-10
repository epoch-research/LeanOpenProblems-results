import Submission.PrefixInterface

namespace Erdos548.Prefix

open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Mean of a predicate on the level of cardinality `k`. -/
def level (f : Finset V → Prop) (k : ℕ) : ℚ :=
  (∑ S ∈ (univ : Finset V).powersetCard k, if f S then (1 : ℚ) else 0) /
    ((Fintype.card V).choose k : ℚ)

/-- Mean over a uniformly chosen level, and a uniformly chosen set on that level. -/
def avg (f : Finset V → Prop) : ℚ :=
  (∑ k ∈ range (Fintype.card V + 1), level f k) / (Fintype.card V + 1 : ℚ)

theorem avg_mono {f g : Finset V → Prop} (h : ∀ S, f S → g S) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k _
  unfold level
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  by_cases hS : f S
  · simp [hS, h S hS]
  · simp only [hS, if_false]; split <;> norm_num

theorem avg_true : avg (fun _ : Finset V => True) = 1 := by
  have H (k : ℕ) (hk : k ∈ range (Fintype.card V + 1)) : level (fun _ : Finset V => True) k = 1 := by
    have hpos := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
    simp [level, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos) : ((Fintype.card V).choose k : ℚ) ≠ 0)]
  simp [avg, sum_congr rfl H]
  positivity

theorem avg_false : avg (fun _ : Finset V => False) = 0 := by simp [avg, level]

variable [DecidableEq V]

/-- The sample space of full orders, with no deduplication assumptions on the underlying type. -/
def orders (V : Type*) [Fintype V] [DecidableEq V] : Finset (List V) :=
  (univ : Finset V).toList.permutations.toFinset

private theorem mem_orders_iff {l : List V} : l ∈ orders V ↔ l.Perm (univ : Finset V).toList := by
  simp only [orders, List.mem_toFinset, List.mem_permutations]

private theorem orders_nonempty : (orders V).Nonempty :=
  ⟨(univ : Finset V).toList, mem_orders_iff.mpr (List.Perm.refl _)⟩

private theorem nodup_of_order {l : List V} (hl : l ∈ orders V) : l.Nodup :=
  (mem_orders_iff.mp hl).nodup_iff.mpr (nodup_toList _)

private theorem length_of_order {l : List V} (hl : l ∈ orders V) : l.length = Fintype.card V := by
  simpa only [length_toList, card_univ] using (mem_orders_iff.mp hl).length_eq

/-- The sites in the first `k` readings. -/
def headSet (k : ℕ) (l : List V) : Finset V := (l.take k).toFinset

private theorem card_headSet {k : ℕ} (hk : k ≤ Fintype.card V) {l : List V} (hl : l ∈ orders V) :
    (headSet k l).card = k := by
  rw [headSet, List.toFinset_card_of_nodup ((List.take_sublist k l).nodup (nodup_of_order hl)),
    List.length_take, length_of_order hl, min_eq_left hk]

private theorem map_mem_orders {l : List V} (hl : l ∈ orders V) (e : Equiv.Perm V) :
    l.map e ∈ orders V := by
  apply mem_orders_iff.mpr
  apply (List.perm_ext_iff_of_nodup ((nodup_of_order hl).map e.injective) (nodup_toList _)).mpr
  intro x
  have hx : e.symm x ∈ l := (mem_orders_iff.mp hl).mem_iff.mpr (by simp)
  rw [iff_true_right (by simp)]
  simpa only [e.apply_symm_apply] using (List.mem_map_of_mem (f := ⇑e) hx)

omit [Fintype V] in
private theorem headSet_map (e : Equiv.Perm V) (k : ℕ) (l : List V) :
    headSet k (l.map e) = (headSet k l).map e.toEmbedding := by
  ext x
  simp only [headSet, ← List.map_take, mem_map, List.mem_toFinset, List.mem_map,
    Equiv.coe_toEmbedding]

private def fiber (k : ℕ) (S : Finset V) := {l ∈ orders V | headSet k l = S}

private theorem card_fiber_eq (k : ℕ) (S T : Finset V) (h : S.card = T.card) :
    (fiber k S).card = (fiber k T).card := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S T h
  have maps (d : Equiv.Perm V) {A B : Finset V} (hd : A.map d.toEmbedding = B) :
      Set.MapsTo (List.map d) (fiber k A) (fiber k B) := by
    intro l hl
    obtain ⟨ho, hA⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨map_mem_orders ho d, (headSet_map d k l).trans (hA ▸ hd)⟩
  have hes : T.map e.symm.toEmbedding = S := by
    rw [← he]
    ext x
    simp
  exact card_nbij' (List.map e) (List.map e.symm) (maps e he) (maps e.symm hes)
    (fun l _ => by simp) (fun l _ => by simp)

/-- Exchangeability: at a fixed admissible length, the prefix set is uniform on its level. -/
theorem sum_orders_headSet (f : Finset V → Prop) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∑ l ∈ orders V, if f (headSet k l) then (1 : ℚ) else 0) =
      ((orders V).card : ℚ) * level f k := by
  let L := (univ : Finset V).powersetCard k
  have maps : ∀ l ∈ orders V, headSet k l ∈ L := fun l hl =>
    mem_powersetCard.mpr ⟨subset_univ _, card_headSet hk hl⟩
  obtain ⟨T, hT⟩ : L.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let m := (fiber k T).card
  have c (S : Finset V) (hS : S ∈ L) : (fiber k S).card = m :=
    card_fiber_eq k S T ((mem_powersetCard.mp hS).2.trans (mem_powersetCard.mp hT).2.symm)
  have total : (orders V).card = (Fintype.card V).choose k * m := calc
    _ = ∑ S ∈ L, (fiber k S).card := card_eq_sum_card_fiberwise (fun l hl => maps l hl)
    _ = ∑ _S ∈ L, m := sum_congr rfl c
    _ = _ := by simp [L, card_powersetCard]
  let a : Finset V → ℚ := fun S => if f S then 1 else 0
  change (∑ l ∈ orders V, a (headSet k l)) = _
  have weighted : (∑ l ∈ orders V, a (headSet k l)) = (m : ℚ) * ∑ S ∈ L, a S := calc
    _ = ∑ S ∈ L, ∑ l ∈ fiber k S, a S := (sum_fiberwise_of_maps_to' maps a).symm
    _ = ∑ S ∈ L, (m : ℚ) * a S := sum_congr rfl fun S hS => by simp [c S hS]
    _ = _ := (mul_sum _ _ _).symm
  rw [weighted, total]
  change _ = (((Fintype.card V).choose k * m : ℕ) : ℚ) * ((∑ S ∈ L, a S) / _)
  push_cast
  field_simp [Nat.ne_of_gt (Nat.choose_pos hk)]

/-- Double-counting the successful prefixes: equivalent permutation formula for `avg`. -/
theorem sum_orders_prefixes (f : Finset V → Prop) :
    (∑ l ∈ orders V, ∑ k ∈ range (Fintype.card V + 1), if f (headSet k l) then (1 : ℚ) else 0) =
      ((orders V).card : ℚ) * (Fintype.card V + 1 : ℚ) * avg f := by
  rw [sum_comm]
  simp_rw [sum_congr rfl (fun k hk => sum_orders_headSet f k (Nat.le_of_lt_succ (mem_range.mp hk))),
    ← mul_sum]
  unfold avg
  field_simp

section Stopping
variable {W : Type*} [DecidableEq W]

private theorem exists_stop (f : Finset W → Prop) (l : List W) :
    ∃ k : ℕ, f (headSet k l) ∨ l.length < k :=
  ⟨l.length + 1, Or.inr (Nat.lt_succ_self _)⟩

/-- First successful prefix, or one more than the list length if there is none. -/
def stop (f : Finset W → Prop) (l : List W) : ℕ := Nat.find (exists_stop f l)

private theorem stop_spec (f : Finset W → Prop) (l : List W) :
    f (headSet (stop f l) l) ∨ l.length < stop f l := Nat.find_spec (exists_stop f l)

private theorem stop_le (f : Finset W → Prop) (l : List W) {k : ℕ}
    (hk : f (headSet k l) ∨ l.length < k) : stop f l ≤ k := Nat.find_min' (exists_stop f l) hk

private theorem stop_bound (f : Finset W → Prop) (l : List W) : stop f l ≤ l.length + 1 :=
  stop_le f l (Or.inr (Nat.lt_succ_self _))

private theorem stop_hits (f : Finset W → Prop) (l : List W) (ht : stop f l ≤ l.length) :
    f (headSet (stop f l) l) := (stop_spec f l).resolve_right (not_lt.mpr ht)

private theorem event_iff {f : Finset W → Prop} (hf : Monotone f) (l : List W) {k : ℕ}
    (hk : k ≤ l.length) : f (headSet k l) ↔ stop f l ≤ k := by
  refine ⟨fun h => stop_le _ _ (Or.inl h), fun ht => ?_⟩
  apply hf _ (stop_hits f l (ht.trans hk))
  intro x hx
  exact List.mem_toFinset.mpr (List.take_subset_take_left l ht (List.mem_toFinset.mp hx))

private theorem sum_eq_length_sub_stop {f : Finset W → Prop} (hf : Monotone f) (l : List W) :
    (∑ k ∈ range (l.length + 1), if f (headSet k l) then (1 : ℚ) else 0) =
      (l.length + 1 : ℚ) - (stop f l : ℚ) := by
  have H (k) (hk : k ∈ range (l.length + 1)) :
      (if f (headSet k l) then (1 : ℚ) else 0) = (if stop f l ≤ k then 1 else 0) := by
    have e := event_iff hf l (Nat.le_of_lt_succ (mem_range.mp hk))
    by_cases ht : stop f l ≤ k
    · simp [ht, e.mpr ht]
    · simp [ht, mt e.mp ht]
  have sets : (range (l.length + 1)).filter (fun k => stop f l ≤ k) = Ico (stop f l) (l.length + 1) := by
    ext k; simp [and_comm]
  rw [sum_congr rfl H, sum_boole, sets, Nat.card_Ico, Nat.cast_sub (stop_bound f l),
    Nat.cast_add, Nat.cast_one]

/-- Leave the specified prefix untouched, and reverse the unread suffix. -/
private def flipAt (i : ℕ) (l : List W) := l.take i ++ (l.drop i).reverse

omit [DecidableEq W] in
private theorem flipAt_perm (i : ℕ) (l : List W) : (flipAt i l).Perm l := by
  simpa only [flipAt, List.take_append_drop] using (l.drop i).reverse_perm.append_left (l.take i)

omit [DecidableEq W] in
private theorem flipAt_of_length_le {i : ℕ} (l : List W) (hi : l.length ≤ i) : flipAt i l = l := by
  simp [flipAt, List.take_of_length_le hi, List.drop_of_length_le hi]

omit [DecidableEq W] in
private theorem flipAt_take {k i : ℕ} (l : List W) (hk : k ≤ i) :
    (flipAt i l).take k = l.take k := by
  by_cases hi : i ≤ l.length
  · rw [flipAt, List.take_append_of_le_length (by simpa [min_eq_left hi] using hk),
      List.take_take, min_eq_left hk]
  · rw [flipAt_of_length_le _ (Nat.le_of_not_ge hi)]

omit [DecidableEq W] in
private theorem flipAt_twice (i : ℕ) (l : List W) : flipAt i (flipAt i l) = l := by
  by_cases hi : i ≤ l.length
  · have hlen : (l.take i).length = i := by simp [min_eq_left hi]
    have hdrop : (flipAt i l).drop i = (l.drop i).reverse := by
      simpa only [hlen, flipAt] using (List.drop_append_length (l₁ := l.take i) (l₂ := (l.drop i).reverse))
    change (flipAt i l).take i ++ ((flipAt i l).drop i).reverse = l
    rw [flipAt_take _ le_rfl, hdrop, List.reverse_reverse, List.take_append_drop]
  · simp [flipAt_of_length_le _ (Nat.le_of_not_ge hi)]

/-- Reverse just the unread suffix at the first `f`-hit. -/
def adaptiveReverse (f : Finset W → Prop) (l : List W) : List W := flipAt (stop f l) l

private theorem stop_adaptiveReverse (f : Finset W → Prop) (l : List W) :
    stop f (adaptiveReverse f l) = stop f l := by
  have same (k : ℕ) (hk : k ≤ stop f l) : (f (headSet k (adaptiveReverse f l)) ∨
      (adaptiveReverse f l).length < k) ↔ (f (headSet k l) ∨ l.length < k) := by
    unfold headSet adaptiveReverse
    rw [flipAt_take _ hk, (flipAt_perm (stop f l) l).length_eq]
  apply (Nat.find_eq_iff (exists_stop f (adaptiveReverse f l))).mpr
  refine ⟨(same _ le_rfl).mpr (stop_spec f l), ?_⟩
  intro k hk h
  exact (not_le_of_gt hk) (stop_le f l ((same k hk.le).mp h))

theorem adaptiveReverse_involutive (f : Finset W → Prop) : Function.Involutive (adaptiveReverse f) := by
  intro l
  change flipAt (stop f (adaptiveReverse f l)) (flipAt (stop f l) l) = l
  rw [stop_adaptiveReverse, flipAt_twice]

/-- Pointwise key: the second witness comes from the end of the *original* list. -/
private theorem stop_product_le {f g h : Finset W → Prop}
    (prod : ∀ A B, Disjoint A B → f A → g B → h (A ∪ B))
    (l : List W) (hn : l.Nodup) :
    stop h (adaptiveReverse f l) ≤ stop f l + stop g l.reverse := by
  let i := stop f l
  let j := stop g l.reverse
  change stop h (flipAt i l) ≤ i + j
  by_cases hij : i + j ≤ l.length
  · have hi : i ≤ l.length := by omega
    have hj : j ≤ l.length - i := by omega
    have front : f (headSet i l) := stop_hits _ _ hi
    have back : g (headSet j l.reverse) := stop_hits _ _ (by simp only [List.length_reverse]; omega)
    have tail : (l.drop i).reverse.take j = l.reverse.take j := by
      rw [List.reverse_drop, List.take_take, min_eq_left hj]
    have dj : Disjoint (headSet i l) (headSet j l.reverse) := by
      apply List.disjoint_toFinset_iff_disjoint.mpr
      have hd : (l.take i ++ l.drop i).Nodup := by rwa [List.take_append_drop]
      intro x hx hy
      apply hd.disjoint hx
      rw [← tail] at hy
      simpa only [List.mem_reverse] using List.take_subset j (l.drop i).reverse hy
    have hlen : (l.take i).length = i := by simp [min_eq_left hi]
    have block : (flipAt i l).take (i + j) = l.take i ++ l.reverse.take j := calc
      _ = (l.take i ++ (l.drop i).reverse).take ((l.take i).length + j) := by rw [hlen]; rfl
      _ = _ := by rw [List.take_length_add_append, tail]
    apply stop_le _ _ (Or.inl ?_)
    simpa only [headSet, block, List.toFinset_append] using prod _ _ dj front back
  · have bound := stop_bound h (flipAt i l)
    rw [(flipAt_perm i l).length_eq] at bound
    omega

end Stopping

/-- An equivalent stopping-time formula for the probability of any monotone event. -/
theorem sum_orders_stop {f : Finset V → Prop} (hf : Monotone f) :
    (∑ l ∈ orders V, (stop f l : ℚ)) =
      ((orders V).card : ℚ) * (Fintype.card V + 1 : ℚ) * (1 - avg f) := by
  have eq := sum_orders_prefixes f
  have H (l : List V) (hl : l ∈ orders V) :
      (∑ k ∈ range (Fintype.card V + 1), if f (headSet k l) then (1 : ℚ) else 0) =
        (Fintype.card V + 1 : ℚ) - (stop f l : ℚ) := by
    simpa only [length_of_order hl] using sum_eq_length_sub_stop hf l
  rw [sum_congr rfl H, sum_sub_distrib, sum_const, nsmul_eq_mul] at eq
  linarith only [eq]

private theorem sum_orders_involution (p : List V → List V) (hp : ∀ l, (p l).Perm l)
    (hinv : Function.Involutive p) (a : List V → ℚ) :
    (∑ l ∈ orders V, a (p l)) = ∑ l ∈ orders V, a l := by
  have maps (l : List V) (hl : l ∈ orders V) : p l ∈ orders V :=
    mem_orders_iff.mpr ((hp l).trans (mem_orders_iff.mp hl))
  exact sum_nbij' p p maps maps (fun l _ => hinv l) (fun l _ => hinv l) (fun _ _ => rfl)

theorem avg_product {f g h : Finset V → Prop} (hf : Monotone f) (hg : Monotone g) (hh : Monotone h)
    (prod : ∀ A B, Disjoint A B → f A → g B → h (A ∪ B)) : avg f + avg g - 1 ≤ avg h := by
  have key : (∑ l ∈ orders V, (stop h (adaptiveReverse f l) : ℚ)) ≤
      ∑ l ∈ orders V, ((stop f l : ℚ) + (stop g l.reverse : ℚ)) := by
    apply sum_le_sum
    intro l hl
    exact_mod_cast stop_product_le prod l (nodup_of_order hl)
  rw [sum_orders_involution (adaptiveReverse f) (fun l => flipAt_perm _ l)
    (adaptiveReverse_involutive f) (fun l => (stop h l : ℚ)), sum_add_distrib,
    sum_orders_involution List.reverse List.reverse_perm List.reverse_reverse (fun l => (stop g l : ℚ)),
    sum_orders_stop hf, sum_orders_stop hg, sum_orders_stop hh, ← mul_add] at key
  have pos : 0 < ((orders V).card : ℚ) * (Fintype.card V + 1 : ℚ) :=
    mul_pos (Nat.cast_pos.mpr orders_nonempty.card_pos) (by positivity)
  have ineq := (mul_le_mul_iff_right₀ pos).mp key
  linarith only [ineq]

end
end Erdos548.Prefix
