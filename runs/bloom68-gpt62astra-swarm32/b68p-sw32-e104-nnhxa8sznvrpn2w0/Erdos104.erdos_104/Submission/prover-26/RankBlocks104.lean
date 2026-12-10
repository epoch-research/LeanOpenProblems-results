import FormalConjecturesUtil

/-! # Rank blocks for two-parameter incidence arrays -/
namespace Erdos104.RankBlocks
open Finset
abbrev Rank := ℕ × ℕ
def cell (k h : ℕ) (p : Rank) : Rank := ((p.1 + h) / k, (p.2 + h) / k)
def rdist (p q : Rank) : ℕ := p.1.dist q.1 + p.2.dist q.2
lemma pos_rdist_of_ne {p q : Rank} (h : p ≠ q) : 0 < rdist p q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  by_cases hx : x = u
  · have hy : y ≠ v := by rintro rfl; exact h (by cases hx; rfl)
    exact Nat.add_pos_right _ (Nat.dist_pos_of_ne hy)
  · exact Nat.add_pos_left (Nat.dist_pos_of_ne hx) _
lemma sum_shift_div (k : ℕ) (hk : 0 < k) (x : ℕ) :
    ∑ h ∈ range k, (x + h) / k = x := by
  induction x with
  | zero => apply sum_eq_zero; intro h hm; simpa using Nat.div_eq_of_lt (mem_range.mp hm)
  | succ x ih =>
    have he := (sum_range_succ' (fun h => (x + h) / k) k).symm.trans
      (sum_range_succ (fun h => (x + h) / k) k)
    simp only [Nat.add_zero, Nat.add_div_right _ hk, ih] at he
    simpa only [Nat.succ_add, Nat.add_succ] using (show
      ∑ h ∈ range k, (x + (h+1)) / k = x + 1 by omega)
lemma sum_shift_dist (k : ℕ) (hk : 0 < k) (x y : ℕ) :
    ∑ h ∈ range k, ((x + h) / k).dist ((y + h) / k) = x.dist y := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this y x (by omega)
    simpa only [Nat.dist_comm y x, Nat.dist_comm ((y + _) / k) ((x + _) / k)] using hh
  have hf (h : ℕ) : (x + h) / k ≤ (y + h) / k := Nat.div_le_div_right (by omega)
  simp only [Nat.dist_eq_sub_of_le (hf _), Nat.dist_eq_sub_of_le hxy]
  rw [sum_tsub_distrib _ fun h _ => hf h, sum_shift_div k hk, sum_shift_div k hk]
lemma sum_cell_rdist (k : ℕ) (hk : 0 < k) (p q : Rank) :
    ∑ h ∈ range k, rdist (cell k h p) (cell k h q) = rdist p q := by
  simp only [rdist, cell, sum_add_distrib, sum_shift_dist k hk]
def variation {α : Type*} (d : α → α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => d x y + variation d (y :: xs)
lemma sum_cell_variation (k : ℕ) (hk : 0 < k) (l : List Rank) :
    ∑ h ∈ range k, variation (fun p q => rdist (cell k h p) (cell k h q)) l =
      variation rdist l := by
  induction l with
  | nil => simp [variation]
  | cons p l ih =>
    cases l with
    | nil => simp [variation]
    | cons q l => simp only [variation, sum_add_distrib, sum_cell_rdist k hk, ih]
def visited (k h : ℕ) (l : List Rank) : Finset Rank := (l.map (cell k h)).toFinset
lemma visited_cons (k h : ℕ) (p : Rank) (l : List Rank) :
    visited k h (p :: l) = insert (cell k h p) (visited k h l) := by simp [visited]
lemma card_visited_le (k h : ℕ) (l : List Rank) :
    (visited k h l).card ≤ 1 + variation (fun p q => rdist (cell k h p) (cell k h q)) l := by
  induction l with
  | nil => simp [variation, visited]
  | cons p l ih =>
    cases l with
    | nil => simp [variation, visited]
    | cons q l =>
      rw [visited_cons, variation]
      by_cases hh : cell k h p = cell k h q
      · have hm : cell k h p ∈ visited k h (q :: l) := by rw [hh, visited_cons]; simp
        rw [insert_eq_of_mem hm]
        omega
      · have hp := pos_rdist_of_ne hh
        have hc := card_insert_le (cell k h p) (visited k h (q :: l))
        omega
lemma sum_card_visited_le (k : ℕ) (hk : 0 < k) (l : List Rank) :
    ∑ h ∈ range k, (visited k h l).card ≤ k + variation rdist l := by
  calc
    _ ≤ ∑ h ∈ range k, (1 + variation (fun p q => rdist (cell k h p) (cell k h q)) l) :=
      sum_le_sum fun h _ => card_visited_le k h l
    _ = _ := by rw [sum_add_distrib, sum_cell_variation k hk]; simp
/-- A common offset works for every label path, with bounded sum of cardinalities. -/
theorem exists_offset {α : Type*} (T : Finset α) (paths : α → List Rank)
    (k : ℕ) (hk : 0 < k) : ∃ h < k,
      k * (∑ a ∈ T, (visited k h (paths a)).card) ≤ k * T.card + ∑ a ∈ T, variation rdist (paths a) := by
  have hsum : (∑ h ∈ range k, ∑ a ∈ T, (visited k h (paths a)).card) ≤
      k * T.card + ∑ a ∈ T, variation rdist (paths a) := by
    rw [sum_comm]
    have hh := sum_le_sum (s := T) (fun a _ => sum_card_visited_le k hk (paths a))
    simpa [sum_add_distrib, Nat.mul_comm T.card] using hh
  have hm := Nat.mul_le_mul_left k hsum
  rw [mul_sum] at hm
  have hs := exists_le_of_sum_le (f := fun h => k * ∑ a ∈ T, (visited k h (paths a)).card)
    (g := fun _ => k * T.card + ∑ a ∈ T, variation rdist (paths a))
    (show (range k).Nonempty from ⟨0, mem_range.mpr hk⟩) (by simpa using hm)
  simpa using hs

def blocks (n k : ℕ) : Finset Rank := range (n / k + 2) ×ˢ range (n / k + 2)
lemma cell_mem_blocks {p : Rank} {n k h : ℕ} (hk : 0 < k) (hh : h < k)
    (hp : p.1 < n ∧ p.2 < n) : cell k h p ∈ blocks n k := by
  have h₁ : (p.1 + h) / k ≤ (n + k) / k := Nat.div_le_div_right (by omega)
  have h₂ : (p.2 + h) / k ≤ (n + k) / k := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right n hk] at h₁ h₂
  simpa [cell, blocks] using And.intro (by omega : (p.1 + h) / k < n/k+2)
    (by omega : (p.2 + h) / k < n/k+2)
lemma blocks_card_mul {n k : ℕ} (hk : k ≤ n) : (blocks n k).card * k^2 ≤ 9 * n^2 := by
  have h₀ := Nat.div_mul_le_self n k
  have h₁ : (n/k + 2) * k ≤ 3*n := by nlinarith
  simp only [blocks, card_product, card_range]
  nlinarith only [Nat.mul_le_mul h₁ h₁]
def load (k h : ℕ) (E : Finset Rank) (b : Rank) : ℕ := (E.filter (fun r => cell k h r = b)).card
lemma load_le_sq {k : ℕ} (hk : 0 < k) (h : ℕ) (E : Finset Rank) (b : Rank) :
    load k h E b ≤ k^2 := by
  let remIndex := fun p : Rank => ((p.1+h)%k, (p.2+h)%k)
  have hh : (E.filter (fun p => cell k h p = b)).card ≤ (range k ×ˢ range k).card := by
    apply card_le_card_of_injOn remIndex
    · intro p hp
      simpa [remIndex] using And.intro (Nat.mod_lt (p.1+h) hk) (Nat.mod_lt (p.2+h) hk)
    · intro p hp q hq hpq
      have hc : cell k h p = cell k h q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      have hx : (p.1+h)/k = (q.1+h)/k := congrArg Prod.fst hc
      have hy : (p.2+h)/k = (q.2+h)/k := congrArg Prod.snd hc
      have hx' : (p.1+h)%k = (q.1+h)%k := congrArg Prod.fst hpq
      have hy' : (p.2+h)%k = (q.2+h)%k := congrArg Prod.snd hpq
      apply Prod.ext
      · have hd := Nat.div_add_mod (p.1+h) k
        rw [hx, hx', Nat.div_add_mod] at hd
        omega
      · have hd := Nat.div_add_mod (p.2+h) k
        rw [hy, hy', Nat.div_add_mod] at hd
        omega
  simpa [load, sq] using hh
lemma sum_load {k h n : ℕ} (hk : 0 < k) (hh : h < k) (E : Finset Rank)
    (hE : ∀ p ∈ E, p.1 < n ∧ p.2 < n) : ∑ b ∈ blocks n k, load k h E b = E.card := by
  simp only [load, sum_card_fiberwise_eq_card_filter]
  congr 1
  apply filter_true_of_mem
  exact fun x hx => cell_mem_blocks hk hh (hE x hx)
noncomputable def labels {α : Type*} (T : Finset α) (paths : α → List Rank)
    (k h : ℕ) (b : Rank) : Finset α := T.filter (fun a => b ∈ visited k h (paths a))
lemma sum_card_labels_le {α : Type*} (T : Finset α) (paths : α → List Rank)
    (k h : ℕ) (B : Finset Rank) :
    ∑ b ∈ B, (labels T paths k h b).card ≤ ∑ a ∈ T, (visited k h (paths a)).card := by
  classical
  calc
    _ = ∑ b ∈ B, ∑ a ∈ T, if b ∈ visited k h (paths a) then 1 else 0 := by
      simp [labels, sum_boole]
    _ = ∑ a ∈ T, ∑ b ∈ B, if b ∈ visited k h (paths a) then 1 else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun a _ => by
      rw [sum_boole]
      exact card_le_card (by intro b hb; exact (mem_filter.mp hb).2)
theorem generic_block_pigeonhole {γ : Type*} (B : Finset γ) (count cost : γ → ℕ)
    {n k d : ℕ} (hd : n ^ 2 ≤ d * ∑ b ∈ B, count b)
    (hcost : k * ∑ b ∈ B, cost b ≤ 12 * n^2) (hnum : B.card * k^2 ≤ 9*n^2)
    (hcap : ∀ b ∈ B, count b ≤ k^2) :
    n^2 ≤ 2*d*k^2*(B.filter (fun b => k^2 ≤ 36*d*count b ∧ cost b ≤ 48*d*k)).card := by
  classical
  let ok := fun b => k^2 ≤ 36*d*count b ∧ cost b ≤ 48*d*k
  have hb (b) (hb : b ∈ B) : 144*d*count b ≤ 4*k^2 + 3*k*cost b +
      (if ok b then 144*d*k^2 else 0) := by
    by_cases h : ok b
    · rw [if_pos h]
      nlinarith only [Nat.mul_le_mul_left (144*d) (hcap b hb)]
    rw [if_neg h, add_zero]
    by_cases hs : 36*d*count b < k^2
    · nlinarith only [hs]
    · have hl : 48*d*k ≤ cost b := by dsimp [ok] at h; omega
      nlinarith only [Nat.mul_le_mul_left (144*d) (hcap b hb), Nat.mul_le_mul_left k hl]
  have ht := sum_le_sum hb
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at ht
  have heq : (∑ i ∈ B, if ok i then 144*d*k^2 else 0) = (B.filter ok).card * (144*d*k^2) := by
    rw [← sum_filter]; simp
  rw [heq] at ht
  change n^2 ≤ 2*d*k^2*(B.filter ok).card
  nlinarith only [hd, ht, hcost, hnum]
/-- From quadratic distinct incidence ranks and bounded summed path variation, extract many densely
occupied bounded-size blocks. Incidences in each block use only the labels traced in that block. -/
theorem many_dense_rank_blocks {α : Type*} (T : Finset α) (paths : α → List Rank)
    (E : Finset Rank) {n d k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hT : T.card ≤ 4*n) (hE : ∀ p ∈ E, p.1 < n ∧ p.2 < n)
    (hV : ∑ a ∈ T, variation rdist (paths a) ≤ 8*n^2) (hδ : n^2 ≤ d*E.card) :
    ∃ h < k, n^2 ≤ 2*d*k^2*((blocks n k).filter (fun b =>
      k^2 ≤ 36*d*load k h E b ∧ (labels T paths k h b).card ≤ 48*d*k)).card := by
  obtain ⟨h,hh,hbudget⟩ := exists_offset T paths k hk
  refine ⟨h,hh,generic_block_pigeonhole _ _ _ ?_ ?_ (blocks_card_mul hkn) (fun b _ => load_le_sq hk h E b)⟩
  · simpa [sum_load hk hh E hE] using hδ
  · have h₁ := Nat.mul_le_mul_left k (sum_card_labels_le T paths k h (blocks n k))
    nlinarith only [hbudget,h₁,Nat.mul_le_mul hkn hT,hV]
end Erdos104.RankBlocks
