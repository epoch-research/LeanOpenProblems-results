import Submission.RankBlocks104

/-! # Joining two ordered rank paths into a cycle -/

namespace Erdos104.JoinCycle

open Finset Erdos104.RankBlocks

/-- If each nonfinal entry carries the cost of its outgoing path edge, summing all
entries gives the variation plus the cost carried by the last entry. -/
private lemma sum_eq_variation_add_last {α β : Type*} (d : β → β → ℕ) (r : α → β)
    (w : α → ℕ) {a : α} {t : List α}
    (hc : (a :: t).IsChain (fun x y => w x = d (r x) (r y))) :
    ((a :: t).map w).sum = variation d ((a :: t).map r) + w ((a :: t).getLast (by simp)) := by
  induction t generalizing a with
  | nil => simp [variation]
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hc
    change w a + ((b :: t).map w).sum =
      (d (r a) (r b) + variation d ((b :: t).map r)) + w ((b :: t).getLast (by simp))
    rw [hab, ih (a := b) ht, Nat.add_assoc]

/-- For a nonempty list without repetitions, `formPerm` adds precisely the closing
edge from the last entry to the first. -/
private lemma sum_formPerm_cons {α β : Type*} [DecidableEq α] (d : β → β → ℕ)
    (r : α → β) (a : α) (t : List α) (hn : (a :: t).Nodup) :
    (∑ x ∈ (a :: t).toFinset, d (r x) (r ((a :: t).formPerm x))) =
      variation d ((a :: t).map r) + d (r ((a :: t).getLast (by simp))) (r a) := by
  let w (x : α) := d (r x) (r ((a :: t).formPerm x))
  have hc : (a :: t).IsChain (fun x y => w x = d (r x) (r y)) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [w, List.formPerm_apply_lt_getElem _ hn i hi]
  calc
    _ = ((a :: t).map w).sum := List.sum_toFinset w hn
    _ = variation d ((a :: t).map r) + w ((a :: t).getLast (by simp)) :=
      sum_eq_variation_add_last d r w hc
    _ = _ := by simp only [w, List.formPerm_apply_getLast]

/-- Concatenation adds at most one edge between the two paths. -/
private lemma variation_map_append_le {α β : Type*} (d : β → β → ℕ) (r : α → β)
    (l₀ l₁ : List α) (B : ℕ) (hb : ∀ x ∈ l₀, ∀ y ∈ l₁, d (r x) (r y) ≤ B) :
    variation d ((l₀ ++ l₁).map r) ≤ variation d (l₀.map r) + variation d (l₁.map r) + B := by
  induction l₀ with
  | nil => simp [variation]
  | cons a l ih =>
    cases l with
    | nil =>
      cases l₁ with
      | nil => simp [variation]
      | cons b t =>
        have hab := hb a (by simp) b (by simp)
        change d (r a) (r b) + variation d ((b :: t).map r) ≤ 0 + variation d ((b :: t).map r) + B
        omega
    | cons b t =>
      have ht := ih fun x hx => hb x (List.mem_cons_of_mem _ hx)
      simpa only [List.cons_append, List.map_cons, variation, Nat.add_assoc] using
        Nat.add_le_add_left ht (d (r a) (r b))

/-- The cyclic successor of the concatenated order costs at most the two path
budgets (`4*n` each) and the join and closing edges (`2*n` each). -/
theorem ordered_cycle (α : Type*) [DecidableEq α] (r : α → Rank) (l₀ l₁ : List α) (n : ℕ)
    (hn : (l₀ ++ l₁).Nodup)
    (hbound : ∀ c ∈ l₀ ++ l₁, (r c).1 < n ∧ (r c).2 < n)
    (h₀ : variation rdist (l₀.map r) ≤ 4*n) (h₁ : variation rdist (l₁.map r) ≤ 4*n) :
    ∃ σ : Equiv.Perm α, σ.IsCycleOn {c | c ∈ l₀ ++ l₁} ∧
      (∑ c ∈ (l₀ ++ l₁).toFinset, rdist (r c) (r (σ c))) ≤ 12*n := by
  refine ⟨(l₀ ++ l₁).formPerm, hn.isCycleOn_formPerm, ?_⟩
  have hd (x : α) (hx : x ∈ l₀ ++ l₁) (y : α) (hy : y ∈ l₀ ++ l₁) :
      rdist (r x) (r y) ≤ 2*n := by
    obtain ⟨hx₁, hx₂⟩ := hbound x hx
    obtain ⟨hy₁, hy₂⟩ := hbound y hy
    unfold rdist Nat.dist
    omega
  have hv := variation_map_append_le rdist r l₀ l₁ (2*n) fun x hx y hy =>
    hd x (List.mem_append_left _ hx) y (List.mem_append_right _ hy)
  generalize hl : l₀ ++ l₁ = l at hn hd hv ⊢
  cases l with
  | nil => simp
  | cons a t =>
    rw [sum_formPerm_cons rdist r a t hn]
    have hclose := hd _ (List.getLast_mem (List.cons_ne_nil a t)) a List.mem_cons_self
    omega

end Erdos104.JoinCycle
