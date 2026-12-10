import Mathlib
set_option autoImplicit false
namespace Erdos104.RankSweep
open Finset
def bin (K l r : ℕ) := (r + l) / K
theorem bin_split_iff {K l : ℕ} (hl : l < K) (r : ℕ) :
    bin K l r ≠ bin K l (r + 1) ↔ l = K - 1 - r % K := by
  have hK : 0 < K := by omega
  have hd : bin K l r ≠ bin K l (r+1) ↔ K ∣ r + l + 1 := by
    simp only [bin, show r + 1 + l = r + l + 1 by omega, Nat.succ_div]
    split <;> simp_all
  rw [hd, ← Nat.mod_eq_sub_iff Nat.zero_lt_one hK, Nat.add_mod_eq_sub, Nat.mod_eq_of_lt hl]
  have := Nat.mod_lt r hK
  split <;> omega
def growth {β : Type*} [DecidableEq β] (s t : Finset β) := (t \ s).card
section Growth
variable {β : Type*} [DecidableEq β]
@[simp] theorem growth_self (s : Finset β) : growth s s = 0 := by simp [growth]
theorem growth_triangle (s t u : Finset β) : growth s u ≤ growth s t + growth t u := by
  exact (card_le_card (show u \ s ⊆ (t \ s) ∪ (u \ t) by grind)).trans (card_union_le ..)
theorem growth_union (s s' t t' : Finset β) :
    growth (s ∪ t) (s' ∪ t') ≤ growth s s' + growth t t' := by
  exact (card_le_card (show (s' ∪ t') \ (s ∪ t) ⊆ (s' \ s) ∪ (t' \ t) by grind)).trans
    (card_union_le ..)
theorem growth_insert (s t : Finset β) (a b : β) :
    growth (insert a s) (insert b t) ≤ (if a = b then 0 else 1) + growth s t := by
  have h := growth_union {a} {b} s t
  by_cases e : a = b
  · simpa [e] using h
  · have hb : growth {a} {b} ≤ 1 := (card_le_card (sdiff_subset : ({b} : Finset β) \ {a} ⊆ {b})).trans (by simp)
    simpa only [singleton_union, if_neg e] using h.trans (Nat.add_le_add_right hb _)
theorem growth_insert_right (s t : Finset β) (a : β) :
    growth s (insert a t) ≤ 1 + growth s t := by
  exact (card_le_card (show insert a t \ s ⊆ {a} ∪ (t \ s) by grind)).trans
    (by simpa [growth] using card_union_le {a} (t \ s))
theorem growth_insert_left (s t : Finset β) (a : β) :
    growth (insert a s) t ≤ growth s t := card_le_card (by intro x; simp; tauto)
end Growth
variable {α : Type*} [DecidableEq α]
def entries (K l : ℕ) : ℕ → List α → Finset (ℕ × α)
  | _, [] => ∅
  | r, x :: xs => insert (bin K l r, x) (entries K l (r+1) xs)
@[simp] theorem entries_append (K l r : ℕ) (xs ys : List α) :
    entries K l r (xs ++ ys) = entries K l r xs ∪ entries K l (r + xs.length) ys := by
  induction xs generalizing r with
  | nil => simp [entries]
  | cons x xs ih => simp [entries, ih, show r + 1 + xs.length = r + (xs.length + 1) by omega]
theorem card_entries_le (K l r : ℕ) (xs : List α) : (entries K l r xs).card ≤ xs.length := by
  induction xs generalizing r with
  | nil => simp [entries]
  | cons x xs ih => exact (card_insert_le ..).trans (Nat.add_le_add_right (ih _) 1)
theorem mem_entries_iff {K l r : ℕ} {xs : List α} {p : ℕ × α} :
    p ∈ entries K l r xs ↔ ∃ (j : ℕ) (hj : j < xs.length), p = (bin K l (r+j), xs[j]) := by
  induction xs generalizing r with
  | nil => simp [entries]
  | cons x xs ih =>
    rw [entries, mem_insert, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨j+1, by simpa using hj, by simpa [show r + 1 + j = r + (j+1) by omega] using h⟩
    · rintro ⟨(_|j), hj, h⟩
      · left; simpa using h
      · right; exact ⟨j, by simpa using hj, by simpa [show r + 1 + j = r + (j+1) by omega] using h⟩
def cut (K l r s : ℕ) : ℕ := if bin K l r = bin K l s then 0 else 1
theorem sum_cut_succ {K : ℕ} (hK : 0 < K) (r : ℕ) :
    ∑ l ∈ range K, cut K l r (r+1) = 1 := by
  have hcut : K - 1 - r % K < K := by omega
  calc
    _ = ∑ l ∈ range K, (if l = K - 1 - r % K then 1 else 0 : ℕ) := by
      apply sum_congr rfl; intro l hl
      have := bin_split_iff (mem_range.mp hl) r
      by_cases h : bin K l r = bin K l (r+1) <;> simp_all [cut]
    _ = 1 := by simp [hcut]
private theorem sum_cut_adj {K r s : ℕ} (hK : 0 < K) (h : r+1 = s ∨ s+1 = r) :
    ∑ l ∈ range K, cut K l r s = 1 := by
  rcases h with h|h
  · subst s; exact sum_cut_succ hK _
  · subst r; simpa only [cut, eq_comm] using sum_cut_succ hK s
theorem shift_charge {K : ℕ} (hK : 0 < K) (xs : List α) {r s : ℕ} (h : r+1 = s ∨ s+1 = r) :
    ∑ l ∈ range K, growth (entries K l r xs) (entries K l s xs) ≤ xs.length := by
  induction xs generalizing r s with
  | nil => simp [entries]
  | cons x xs ih =>
    calc
      _ ≤ ∑ l ∈ range K, (cut K l r s + growth (entries K l (r+1) xs) (entries K l (s+1) xs)) := by
        apply sum_le_sum; intro l _
        simpa [entries, cut] using growth_insert (entries K l (r+1) xs) (entries K l (s+1) xs)
          (bin K l r, x) (bin K l s, x)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_cut_adj hK h]; have := ih (r := r+1) (s := s+1) (by omega)
        simp only [List.length_cons]; omega
private theorem strip_prefix (K l : ℕ) (p xs ys : List α) :
    growth (entries K l 0 (p ++ xs)) (entries K l 0 (p ++ ys)) ≤
      growth (entries K l p.length xs) (entries K l p.length ys) := by
  simpa only [entries_append, zero_add, growth_self] using
    growth_union (entries K l 0 p) (entries K l 0 p) (entries K l p.length xs) (entries K l p.length ys)
theorem insert_charge {K : ℕ} (hK : 0 < K) (p q : List α) (a : α) :
    ∑ l ∈ range K, growth (entries K l 0 (p ++ q)) (entries K l 0 (p ++ a::q)) ≤ K + q.length := by
  calc
    _ ≤ ∑ l ∈ range K, (1 + growth (entries K l p.length q) (entries K l (p.length+1) q)) := by
      exact sum_le_sum fun l _ => (strip_prefix K l p q (a::q)).trans (growth_insert_right ..)
    _ ≤ _ := by simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] using
                   Nat.add_le_add_left (shift_charge hK q (r := p.length) (s := p.length+1) (Or.inl rfl)) K
theorem delete_charge {K : ℕ} (hK : 0 < K) (p q : List α) (a : α) :
    ∑ l ∈ range K, growth (entries K l 0 (p ++ a::q)) (entries K l 0 (p ++ q)) ≤ q.length := by
  exact (sum_le_sum fun l (_ : l ∈ range K) =>
    (strip_prefix K l p (a::q) q).trans (growth_insert_left ..)).trans
      (shift_charge hK q (r := p.length+1) (s := p.length) (Or.inr rfl))
theorem swap_charge {K : ℕ} (hK : 0 < K) (p q : List α) (a b : α) :
    ∑ l ∈ range K, growth (entries K l 0 (p ++ a::b::q)) (entries K l 0 (p ++ b::a::q)) ≤ 2 := by
  let r := p.length
  calc
    _ ≤ ∑ l ∈ range K, (cut K l r (r+1) + cut K l (r+1) r) := by
      apply sum_le_sum; intro l _; apply (strip_prefix ..).trans
      change growth (insert (_,a) (insert (_,b) _)) (insert (_,b) (insert (_,a) _)) ≤ _
      rw [insert_comm (bin K l r, b)]
      have h₁ := growth_insert (insert (bin K l (r+1),b) (entries K l (r+1+1) q))
        (insert (bin K l r,b) (entries K l (r+1+1) q)) (bin K l r,a) (bin K l (r+1),a)
      have h₂ := growth_insert (entries K l (r+1+1) q) (entries K l (r+1+1) q)
        (bin K l (r+1),b) (bin K l r,b)
      exact h₁.trans (by simpa [cut] using Nat.add_le_add_left h₂ (if (bin K l r,a) = (bin K l (r+1),a) then 0 else 1))
    _ = _ := by rw [sum_add_distrib, sum_cut_succ hK, sum_cut_adj hK (Or.inr rfl)]
inductive Script (start : List α) : List α → ℕ → ℕ → Prop
  | nil : Script start start 0 0
  | swap {s c} (p q : List α) (a b : α) : Script start (p ++ a::b::q) s c →
      Script start (p ++ b::a::q) (s+1) c
  | ins {s c} (p q : List α) (a : α) : Script start (p ++ q) s c →
      Script start (p ++ a::q) s (c+1)
  | del {s c} (p q : List α) (a : α) : Script start (p ++ a::q) s c →
      Script start (p ++ q) s (c+1)
private theorem sum_growth_triangle (K : ℕ) (u v z : List α) :
    ∑ l ∈ range K, growth (entries K l 0 u) (entries K l 0 z) ≤
      (∑ l ∈ range K, growth (entries K l 0 u) (entries K l 0 v)) +
       ∑ l ∈ range K, growth (entries K l 0 v) (entries K l 0 z) := by
  rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => growth_triangle ..
private theorem Script.split_charge {K s c : ℕ} (hK : 0 < K) {u v : List α}
    (path : Script u v s c) : ∃ births deaths : ℕ, c = births + deaths ∧
    ∑ l ∈ range K, growth (entries K l 0 u) (entries K l 0 v) ≤
      2*s + K*births + (v.length + deaths)*c := by
  induction path with
  | nil => exact ⟨0,0,rfl,by simp⟩
  | swap p q a b _ ih =>
    obtain ⟨i,d,hs,h⟩ := ih
    exact ⟨i,d,hs,(sum_growth_triangle ..).trans ((Nat.add_le_add h (swap_charge hK p q a b)).trans
      (by simp only [List.length_append,List.length_cons]; omega))⟩
  | @ins s c p q a _ ih =>
    obtain ⟨i,d,hs,h⟩ := ih
    have mono : ((p++q).length+d)*c ≤ ((p++a::q).length+d)*c :=
      Nat.mul_le_mul_right _ (by simp)
    have len : q.length ≤ (p++a::q).length+d := by simp; omega
    exact ⟨i+1,d,by omega,(sum_growth_triangle ..).trans ((Nat.add_le_add h (insert_charge hK p q a)).trans
      (by simp only [Nat.mul_succ]; omega))⟩
  | @del s c p q a _ ih =>
    obtain ⟨i,d,hs,h⟩ := ih
    have eq : (p++a::q).length+d = (p++q).length+(d+1) := by simp; omega
    have len : q.length ≤ (p++q).length+(d+1) := by simp; omega
    rw [eq] at h
    exact ⟨i,d+1,by omega,(sum_growth_triangle ..).trans ((Nat.add_le_add h (delete_charge hK p q a)).trans
      (by rw [Nat.mul_succ]; omega))⟩
theorem Script.charge {K R s c : ℕ} (hK : 0 < K) {u v : List α} (path : Script u v s c)
    (hR : v.length ≤ R) :
    ∑ l ∈ range K, growth (entries K l 0 u) (entries K l 0 v) ≤ 2*s + (K+R)*c := by
  by_cases few : c ≤ K
  · obtain ⟨i,d,hc,h⟩ := path.split_charge hK
    calc
      _ ≤ 2*s + K*i + (v.length+d)*c := h
      _ = 2*s + K*i + v.length*c + d*c := by ring
      _ ≤ 2*s + K*i + R*c + d*K := by gcongr
      _ = _ := by rw [hc]; ring
  · calc
      _ ≤ K*R := by
        simpa only [growth, sum_const, card_range, smul_eq_mul] using
          (sum_le_sum (fun l (_ : l ∈ range K) => ((card_le_card (sdiff_subset :
            entries K l 0 v \ entries K l 0 u ⊆ entries K l 0 v)).trans (card_entries_le K l 0 v)).trans hR))
      _ ≤ c*R := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [add_mul, Nat.mul_comm c R]; omega
end Erdos104.RankSweep
