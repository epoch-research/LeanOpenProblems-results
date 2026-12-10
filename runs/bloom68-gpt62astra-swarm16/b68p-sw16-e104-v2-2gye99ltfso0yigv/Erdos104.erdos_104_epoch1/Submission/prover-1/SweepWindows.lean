import Submission.SweepEdits
set_option autoImplicit false
namespace Erdos104.RankSweep
open Finset
abbrev Block := ℕ × ℕ
def grid (n R K : ℕ) : Finset Block := range (n/K+1) ×ˢ range (R/K+2)
def levelsIn (n K w : ℕ) : Finset ℕ := (range n).filter fun t => t/K = w
theorem card_levelsIn_le {K : ℕ} (hK : 0 < K) (n w : ℕ) : (levelsIn n K w).card ≤ K := by
  let f := fun t : ℕ => t % K
  have inj : Set.InjOn f ↑(levelsIn n K w) := by
    intro i hi j hj h
    exact Nat.ext_div_mod ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  rw [← card_image_of_injOn inj, ← card_range K]
  apply card_le_card; rintro _ h
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.mod_lt _ hK)
theorem address_mem_grid {t r n R K l : ℕ} (ht : t < n) (hr : r < R) (hl : l < K) :
    (t/K, bin K l r) ∈ grid n R K := by
  have hK : 0 < K := by omega
  have hw := Nat.div_le_div_right (c := K) ht.le
  have hb := Nat.div_le_div_right (c := K) (show r + l ≤ R + K by omega)
  rw [Nat.add_div_right R hK] at hb
  simp only [grid, mem_product, mem_range, bin]; omega
structure Trace (α : Type*) (n R : ℕ) where
  row : ℕ → List α
  swaps : ℕ → ℕ
  changes : ℕ → ℕ
  bounded : ∀ t < n, (row t).length ≤ R
  step : ∀ t, t+1 < n → Script (row t) (row (t+1)) (swaps t) (changes t)
namespace Trace
variable {α : Type*} {n R : ℕ}
def S (D : Trace α n R) := ∑ t ∈ range (n-1), D.swaps t
def C (D : Trace α n R) := ∑ t ∈ range (n-1), D.changes t
def budget (D : Trace α n R) (K : ℕ) :=
  K*R*(1+(n-1)/K) + 2*D.S + (K+R)*D.C
end Trace
variable {α : Type*} [DecidableEq α]
private def tag (w : ℕ) : (ℕ × α) ↪ Block × α where
  toFun p := ((w, p.1), p.2)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h
private def slice (row : ℕ → List α) (K l t : ℕ) :=
  (entries K l 0 (row t)).map (tag (t/K))
def seen (row : ℕ → List α) (K l n : ℕ) : Finset (Block × α) :=
  (range n).biUnion (slice row K l)
private theorem seen_succ (row : ℕ → List α) (K l t : ℕ) :
    seen row K l (t+1) = slice row K l t ∪ seen row K l t := by
  simp [seen, range_add_one]
theorem mem_seen_iff {row : ℕ → List α} {K l n : ℕ} {b : Block} {a : α} :
    (b,a) ∈ seen row K l n ↔ ∃ t < n, t/K = b.1 ∧ (b.2,a) ∈ entries K l 0 (row t) := by
  obtain ⟨w,j⟩ := b
  simp only [seen, mem_biUnion, mem_range, slice, mem_map]
  constructor
  · rintro ⟨t, ht, ⟨i,x⟩, hmem, heq⟩
    change ((t/K,i),x) = ((w,j),a) at heq
    cases heq
    exact ⟨t, ht, rfl, hmem⟩
  · rintro ⟨t, ht, hw, hmem⟩
    exact ⟨t, ht, (j,a), hmem, by simp [tag, hw]⟩
def occupants (row : ℕ → List α) (K l n : ℕ) (b : Block) : Finset α :=
  ((seen row K l n).filter fun p => p.1 = b).image Prod.snd
@[simp] theorem mem_occupants {row : ℕ → List α} {K l n : ℕ} {b : Block} {a : α} :
    a ∈ occupants row K l n b ↔ (b,a) ∈ seen row K l n := by
  simp only [occupants, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨w,x⟩, ⟨h,rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(b,a), ⟨h,rfl⟩, rfl⟩
theorem mem_occupants_iff {row : ℕ → List α} {K l n : ℕ} {b : Block} {a : α} :
    a ∈ occupants row K l n b ↔ ∃ t < n, t/K = b.1 ∧
      ∃ (r : ℕ) (hr : r < (row t).length), b.2 = bin K l r ∧ a = (row t)[r] := by
  simp only [mem_occupants, mem_seen_iff, mem_entries_iff, zero_add, Prod.mk.injEq]
namespace Trace
variable {n R : ℕ} (D : Trace α n R)
def load (K l : ℕ) := ∑ b ∈ grid n R K, (occupants D.row K l n b).card
theorem load_eq_card_seen {K l : ℕ} (hl : l < K) : D.load K l = (seen D.row K l n).card := by
  have hm : Set.MapsTo Prod.fst (seen D.row K l n : Set (Block × α)) (grid n R K : Set Block) := by
    rintro ⟨b,a⟩ h
    obtain ⟨t,ht,hw,r,hr,hb,_⟩ := mem_occupants_iff.mp (mem_occupants.mpr h)
    have := address_mem_grid ht (hr.trans_le (D.bounded t ht)) hl
    change b ∈ grid n R K; rcases b with ⟨w,j⟩; simpa only [hw, ← hb] using this
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl; intro b _
  apply card_image_of_injOn
  rintro ⟨x,a⟩ ha ⟨y,d⟩ hd e
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm) e
private theorem more_restart {K l t : ℕ} (ht : t < n) :
    (seen D.row K l (t+1)).card ≤ (seen D.row K l t).card + R := by
  rw [seen_succ]
  have h : (slice D.row K l t).card ≤ R := by
    simpa [slice] using (card_entries_le K l 0 (D.row t)).trans (D.bounded t ht)
  exact (card_union_le ..).trans (by omega)
private theorem more_same {K l t : ℕ} (hw : t/K = (t+1)/K) :
    (seen D.row K l (t+1+1)).card ≤ (seen D.row K l (t+1)).card +
      growth (entries K l 0 (D.row t)) (entries K l 0 (D.row (t+1))) := by
  have sub : slice D.row K l t ⊆ seen D.row K l (t+1) := by rw [seen_succ]; exact subset_union_left
  rw [seen_succ D.row K l (t+1), ← card_sdiff_add_card, add_comm]
  apply Nat.add_le_add_left
  have h := card_le_card (show slice D.row K l (t+1) \ seen D.row K l (t+1) ⊆
      slice D.row K l (t+1) \ slice D.row K l t by grind)
  simpa only [slice, hw, ← Finset.map_sdiff, card_map, growth] using h
private theorem prefix_bound {K : ℕ} (hK : 0 < K) (t : ℕ) (ht : t < n) :
    ∑ l ∈ range K, (seen D.row K l (t+1)).card ≤
      K*R*(1+t/K) + 2*(∑ i ∈ range t, D.swaps i) + (K+R)*(∑ i ∈ range t, D.changes i) := by
  induction t with
  | zero => simpa [seen] using (sum_le_sum fun l (_ : l ∈ range K) => D.more_restart (K := K) (l := l) ht)
  | succ t ih =>
    have old := ih (Nat.lt_of_succ_lt ht)
    by_cases hw : t/K = (t+1)/K
    · calc
        _ ≤ (∑ l ∈ range K, (seen D.row K l (t+1)).card) +
            ∑ l ∈ range K, growth (entries K l 0 (D.row t)) (entries K l 0 (D.row (t+1))) := by
              rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => D.more_same hw
        _ ≤ _ := (Nat.add_le_add old ((D.step t ht).charge hK (D.bounded _ ht))).trans (by
          rw [← hw, sum_range_succ, sum_range_succ]; ring_nf; rfl)
    · have jump : (t+1)/K = t/K+1 := by
        by_cases h : K ∣ t + 1
        · exact Nat.succ_div_of_dvd h
        · exact (hw (Nat.succ_div_of_not_dvd h).symm).elim
      calc
        _ ≤ (∑ l ∈ range K, (seen D.row K l (t+1)).card) + K*R := by
          simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul] using
            (sum_le_sum fun l (_ : l ∈ range K) => D.more_restart (K := K) (l := l) ht)
        _ ≤ _ := (Nat.add_le_add_right old _).trans (by
          simp only [jump, sum_range_succ, Nat.mul_add, Nat.mul_one]; omega)
theorem sum_load_le {K : ℕ} (hK : 0 < K) : ∑ l ∈ range K, D.load K l ≤ D.budget K := by
  calc
    _ = ∑ l ∈ range K, (seen D.row K l n).card := sum_congr rfl fun _ hl => D.load_eq_card_seen (mem_range.mp hl)
    _ ≤ _ := by
      cases n with
      | zero => simp [seen]
      | succ t => simpa [budget, S, C] using D.prefix_bound hK t (Nat.lt_succ_self _)
end Trace
end Erdos104.RankSweep
