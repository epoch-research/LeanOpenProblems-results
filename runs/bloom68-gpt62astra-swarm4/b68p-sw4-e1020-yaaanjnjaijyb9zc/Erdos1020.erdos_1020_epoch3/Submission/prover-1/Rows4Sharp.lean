import Submission.Rows4Geometry

/-! # Equality on the unrestricted 1112 row board

Take the first three vertices in each block as good. A row needs three good
vertices. Count 1 per good vertex and 2 at hole label 16: all nine compulsory
edges also have cost at least 3, whereas the entire board has cost 14. -/
namespace Erdos1020.Rows4
open PB

def exampleRows (i : Nat) : Bool := decide (3 ≤ (List.range 4).countP fun j => slot i j < 3)
private def price (v : Fin 19) : Nat := if v.val < 16 ∧ v.val%4 < 3 then 1 else if v.val=16 then 2 else 0
private def cost (e : Edge) := ∑ v ∈ e, price v
private theorem cost_mono {a b : Edge} (h : a ⊆ b) : cost a ≤ cost b := Finset.sum_le_sum_of_subset_of_nonneg h (by simp)

private def joined (l : List Edge) : Edge := l.foldr (· ∪ ·) ∅
private theorem mem_joined (l : List Edge) (v : Fin 19) : v ∈ joined l ↔ ∃ e ∈ l, v ∈ e := by
  induction l with
  | nil => simp [joined]
  | cons e l ih => simp only [joined, List.foldr_cons, Finset.mem_union]; rw [← joined,ih]; simp

private theorem cost_joined (l : List Edge) (h : l.Pairwise Disjoint) : cost (joined l) = (l.map cost).sum := by
  induction l with
  | nil => simp [joined,cost]
  | cons e l ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    have hd : Disjoint e (joined l) := Finset.disjoint_left.mpr (by
      intro v hv hh; obtain ⟨f,hf,hv'⟩ := (mem_joined l v).mp hh; exact Finset.disjoint_left.mp (ha f hf) hv hv')
    change cost (e ∪ joined l) = _
    have eqc : cost (e ∪ joined l) = cost e + cost (joined l) := Finset.sum_union hd
    simp [eqc,ih hb]

private theorem cost_board {e : Edge} (he : e ∈ board exampleRows) : 3 ≤ cost e := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he; obtain ⟨hlim,hh⟩ := Finset.mem_filter.mp hi
  have check : ∀ j : Fin 521, (512 ≤ j.val ∨ exampleRows j) → 3 ≤ cost (edge j) := by decide +kernel
  exact check ⟨i,Finset.mem_range.mp hlim⟩ hh

theorem example_good : Good exampleRows := by
  constructor
  · intro i _ j _ hle hx; apply decide_eq_true
    apply (of_decide_eq_true hx : 3 ≤ _).trans
    apply List.countP_mono_left
    intro k hk h
    have := of_decide_eq_true (List.all_eq_true.mp hle k hk); have ht : slot j k < 3 := of_decide_eq_true h
    exact decide_eq_true (by omega)
  · intro l hlen hmem hp
    have low (q : List Edge) (hc : ∀ e ∈ q, 3 ≤ cost e) : 3*q.length ≤ (q.map cost).sum := by
      induction q with
      | nil => simp
      | cons e q ih =>
        have h1 := hc e (by simp); have h2 := ih (fun f hf => hc f (by simp [hf])); simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
    have lo := low l (fun e he => cost_board (hmem e he)); rw [hlen, ← cost_joined _ hp] at lo
    have hi := cost_mono (Finset.subset_univ (joined l)); have tot : cost Finset.univ = 14 := by decide +kernel
    omega

theorem sharp : ∃ x : Model, Good x ∧ a3 x = 108 ∧ h4 x = 67 :=
  ⟨exampleRows, example_good, by decide +kernel, by decide +kernel⟩
#print axioms sharp
end Erdos1020.Rows4
