import Submission.ShadowRepeatPool

/-! Turning few independent-point blue copies into a small hitting set, and
double-counting local defects on the original block labels. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

variable {P : Type u} {B : Type v} [Fintype P] [Fintype B] (T : Trace P B)

structure Hits (D : Finset (Finset P)) : Prop where
  blue : D ⊆ T.blue
  hits : ∀ p ∈ blueCopies sideRows T.blue, ∃ i, tripleSet (p ∘ sideRows i) ∈ D

/-- The constants come from `sides_many` for exactly the six open sides. -/
theorem small_hits (ε : ℝ) (hε : 0 < ε) : ∃ c > (0 : ℝ), ∃ N : ℕ,
    ∀ (P : Type u) [Fintype P] (B : Type v) [Fintype B] (T : Trace P B), N ≤ Fintype.card P →
    ((blueCopies sideRows T.blue).card : ℝ) < c*(Fintype.card P : ℝ)^7 →
    ∃ D, Hits T D ∧ (D.card : ℝ) < ε*(Fintype.card P : ℝ)^3 := by
  obtain ⟨c,hc,N,h⟩ := sides_many.{u} ε hε
  refine ⟨c,hc,N,?_⟩; intro P _ B _ T hn hfew
  have hf : ¬BlueFar sideRows T.blue ε := fun hh ↦ hfew.not_ge (h P hn T.blue hh)
  unfold BlueFar at hf; push Not at hf
  obtain ⟨D,hd,hh,hcost⟩ := hf; exact ⟨D,⟨hd,hh⟩,hcost⟩

/-- Include the diagonal to charge sample collisions in the same sum. -/
def badOn (b : B) : Finset (P × P) := (T.block b).diag ∪
  T.badPairs.filter (fun xy ↦ b ∈ T.pool {xy.1,xy.2})

def hitsOn (D : Finset (Finset P)) (b : B) := D.filter (fun u ↦ b ∈ T.pool u)

theorem badOn_of_mem {b : B} {x y : P} (hx : x ∈ T.block b) (hy : y ∈ T.block b)
    (h : x = y ∨ T.bad x y) : (x,y) ∈ badOn T b := by
  by_cases he : x = y
  · subst y; exact mem_union_left _ (by simp [hx])
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he,h.resolve_left he⟩,
      mem_pool.mpr (insert_subset hx (singleton_subset_iff.mpr hy))⟩)

private theorem interchange {X Y : Type*} [Fintype Y] (S : Finset X) (f : X → Finset Y) :
    (∑ y, ((S.filter fun x ↦ y ∈ f x).card : ℝ)) = ∑ x ∈ S, ((f x).card : ℝ) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]; simp

theorem hitsOn_sum {D : Finset (Finset P)} (hh : Hits T D) :
    (∑ b, ((hitsOn T D b).card : ℝ)) ≤ H*(D.card : ℝ) := by
  rw [show (∑ b, ((hitsOn T D b).card : ℝ)) = ∑ u ∈ D, (T.mult u : ℝ) from interchange D T.pool]
  calc _ ≤ ∑ _u ∈ D, (H : ℝ) := by
          apply sum_le_sum; intro u hu
          exact_mod_cast (mem_filter.mp (hh.blue hu)).2.2.2.le
       _ = _ := by simp [mul_comm]

theorem badOn_sum {k δ : ℝ} (h : T.AtScale k δ) :
    (∑ b, ((badOn T b).card : ℝ)) ≤ (∑ b, ((T.block b).card : ℝ)) + ((1+δ)*k)*T.badPairs.card := by
  have hu (b : B) : ((badOn T b).card : ℝ) ≤ (T.block b).card +
      ((T.badPairs.filter fun xy ↦ b ∈ T.pool {xy.1,xy.2}).card : ℝ) := by
    exact_mod_cast (card_union_le (s := (T.block b).diag) (t := T.badPairs.filter fun xy ↦ b ∈ T.pool {xy.1,xy.2})).trans_eq (by rw [diag_card])
  refine (sum_le_sum fun b _ ↦ hu b).trans ?_
  rw [sum_add_distrib,interchange T.badPairs (fun xy ↦ T.pool {xy.1,xy.2})]
  gcongr
  calc _ ≤ ∑ _xy ∈ T.badPairs, (1+δ)*k := by
          apply sum_le_sum; intro xy hxy
          exact h.pair_cap _ _ (mem_filter.mp hxy).2.1
       _ = _ := by simp [mul_comm]

end
end Shadow713.Trace.Repeat
