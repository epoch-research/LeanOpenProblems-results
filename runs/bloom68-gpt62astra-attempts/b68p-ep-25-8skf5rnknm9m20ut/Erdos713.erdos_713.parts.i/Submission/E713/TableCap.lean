import Submission.E713.TableSquare
import Submission.E713.TableFibers

/-! # One bounded reservoir per witness pair

At the four-set cutoff no packing maximality is needed. At equality, a
three-element reservoir on a codegree-three pair is the *entire* pool.
-/
namespace E713.Table
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def bag (m : ℕ) (p : V × V) := if h : m ≤ (pool G p).card then (exists_subset_card_eq h).choose else ∅
lemma bag_sub (m : ℕ) (p : V × V) : bag G m p ⊆ pool G p := by
  dsimp [bag]; split_ifs with h; exact (exists_subset_card_eq h).choose_spec.1; exact empty_subset _
lemma bag_size (m : ℕ) {p : V × V} (h : m ≤ (pool G p).card) : (bag G m p).card = m := by
  simpa only [bag,dif_pos h] using (exists_subset_card_eq h).choose_spec.2
lemma bag_cap (m : ℕ) (p : V × V) : (bag G m p).card ≤ m := by
  by_cases h : m ≤ (pool G p).card; exact (bag_size G m h).le; simp [bag,h]
lemma bag_full {m : ℕ} {p : V × V} (h : (pool G p).card = m) : bag G m p = pool G p :=
  eq_of_subset_of_card_le (bag_sub ..) (by rw [bag_size G m h.ge,h])

def bounded (K : ℕ) (s : Finset V) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → cn G a b ≤ K

def legal (m K : ℕ) (a b c : V) := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ bounded G K {a,b,c} ∧
    ∃ p : V × V, p.1 ≠ p.2 ∧ ({a,b,c} : Finset V) ⊆ bag G m p

def capped (m K : ℕ) : Menu G where
  out a b := univ.filter (legal G m K a b)
  swap := by
    intro a b c h; obtain ⟨hab,hac,hbc,hk,hw⟩ := (mem_filter.mp h).2
    apply mem_filter.mpr; refine ⟨mem_univ _,hab.symm,hbc,hac,?_⟩
    rw [insert_comm b a]; exact ⟨hk,hw⟩
  turn := by
    intro a b c h; obtain ⟨hab,hac,hbc,hk,hw⟩ := (mem_filter.mp h).2
    apply mem_filter.mpr; refine ⟨mem_univ _,hac,hab,hbc.symm,?_⟩
    rw [pair_comm c b]; exact ⟨hk,hw⟩
  ne := fun h ↦ (mem_filter.mp h).2.1
  witnesses := by
    intro a b c h; obtain ⟨_,_,_,_,p,hp,sub⟩ := (mem_filter.mp h).2
    have hm (z) (hz : z ∈ ({a,b,c} : Finset V)) := (mem_mates G).mp (bag_sub G m p (sub hz))
    refine ⟨![p.1,p.2],?_,?_⟩
    · intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | exact (hp e).elim | exact (hp e.symm).elim
    · have ha := hm a (by simp); have hb := hm b (by simp); have hc := hm c (by simp)
      intro i; fin_cases i; exact ⟨ha.1,hb.1,hc.1⟩; exact ⟨ha.2,hb.2,hc.2⟩

lemma mem_capped {m K : ℕ} {a b c : V} : c ∈ (capped G m K).out a b ↔ legal G m K a b c := mem_filter_univ c

lemma capped_cap (m K : ℕ) (a b : V) : ((capped G m K).out a b).card ≤ K^2*m := by
  by_cases non : ((capped G m K).out a b).Nonempty
  · obtain ⟨c,hc⟩ := non
    obtain ⟨hab,_,_,bd,_⟩ := (mem_capped G).mp hc
    have hk := bd a (by simp) b (by simp) hab
    have cover z (hz : z ∈ (capped G m K).out a b) : ∃ p ∈ neighbors G (a,b), z ∈ bag G m p := by
      obtain ⟨_,_,_,_,p,hp,hs⟩ := (mem_capped G).mp hz
      have op : Opp G p (a,b) := ⟨hp,hab,bag_sub G m _ (hs (by simp)),bag_sub G m _ (hs (by simp))⟩
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,opp_sym G op⟩,hs (by simp)⟩
    exact (card_cover _ _ _ cover (fun p _ ↦ bag_cap G m p)).trans
      (Nat.mul_le_mul_right m ((neighbors_cap G (a,b)).trans (Nat.pow_le_pow_left hk 2)))
  · simp [not_nonempty_iff_eq_empty.mp non]

/-- S2 before applying the ambiguity estimate. Every excess pair outside the
shadow charges one ambiguous pair of codegree at most `K`. -/
theorem excess_bound (t : ℝ) (K : ℕ) (ht : t ≤ K) :
    (excess G).card ≤ shadow G t + (capped G 4 K).count * K^2 := by
  let A := univ.filter fun p : V × V ↦ (capped G 4 K).amb p.1 p.2
  let f (p : V × V) := if num G p ≤ K then neighbors G p else ∅
  have cover : excess G ⊆ shadowSet G t ∪ A.biUnion f := by
    intro p hp; by_cases hh : p ∈ shadowSet G t; exact mem_union_left _ hh
    have he := (mem_filter.mp hp).2
    have hn : p.1 ≠ p.2 := by intro e; simp [num,cn,e] at he
    have hs := bag_size G 4 ((pool_card G hn).symm ▸ he)
    have bd : bounded G K (bag G 4 p) := by
      intro a ha b hb hab
      have ho : Opp G p (a,b) := ⟨hn,hab,bag_sub G 4 _ ha,bag_sub G 4 _ hb⟩
      have lt : (cn G a b : ℝ) < t := lt_of_not_ge fun ht ↦ hh (mem_filter.mpr ⟨mem_univ _,(a,b),ho,ht⟩)
      exact_mod_cast lt.le.trans ht
    obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := three_lt_card_iff.mp (by omega : 3 < (bag G 4 p).card)
    have output (z) (hz : z ∈ bag G 4 p) (haz : a ≠ z) (hbz : b ≠ z) : z ∈ (capped G 4 K).out a b := by
      have sub : ({a,b,z} : Finset V) ⊆ bag G 4 p := by simp [insert_subset_iff,ha,hb,hz]
      exact (mem_capped G).mpr ⟨hab,haz,hbz,fun x hx y hy ↦ bd x (sub hx) y (sub hy),p,hn,sub⟩
    have amb : (capped G 4 K).amb a b := one_lt_card.mpr ⟨c,output c hc hac hbc,d,output d hd had hbd,hcd⟩
    have hop : Opp G p (a,b) := ⟨hn,hab,bag_sub G 4 _ ha,bag_sub G 4 _ hb⟩
    apply mem_union_right; apply mem_biUnion.mpr; refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,amb⟩,?_⟩
    rw [show f (a,b) = neighbors G (a,b) from if_pos (bd a ha b hb hab)]
    exact mem_filter.mpr ⟨mem_univ _,opp_sym G hop⟩
  have cap (p) (_ : p ∈ A) : (f p).card ≤ K^2 := by
    dsimp [f]; split_ifs with h; exact (neighbors_cap G p).trans (Nat.pow_le_pow_left h 2); simp
  have cf := card_biUnion_le (s := A) (t := f) |>.trans (sum_le_sum cap)
  simpa [shadow_card,A,Menu.count] using (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left cf _))

end
end E713.Table
