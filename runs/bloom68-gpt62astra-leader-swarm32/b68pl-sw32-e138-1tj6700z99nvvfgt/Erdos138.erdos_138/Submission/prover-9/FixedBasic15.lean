import Submission.QDefs

/-! # Auxiliary finite sets for the fixed-parameter quantized-coloring assembly -/
namespace Erdos138.Q
open Finset

variable {N k : ℕ}

open scoped Classical in
noncomputable def tests (N k : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter (fun p ↦ Feasible N k p.1 p.2)

@[simp] theorem mem_tests (a d : ℕ) : (a,d) ∈ tests N k ↔ Feasible N k a d := by
  classical
  simp only [tests,mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨And.right, fun h ↦ ⟨⟨h.1,h.2.1⟩,h⟩⟩

theorem card_tests_le (N k : ℕ) : (tests N k).card ≤ N^2 := by
  classical
  simpa only [tests,Finset.card_product, card_range, pow_two] using
    Finset.card_filter_le ((range N) ×ˢ (range N)) (fun p ↦ Feasible N k p.1 p.2)

theorem feasible_of_bound (hk : 2 ≤ k) {a d : ℕ} (hd : 0<d) (h : a+(k-1)*d<N) : Feasible N k a d :=
  ⟨(Nat.le_add_right _ _).trans_lt h,
   (Nat.le_mul_of_pos_left d (show 0<k-1 by omega)).trans (Nat.le_add_left _ _) |>.trans_lt h,
   hd,h⟩

def rowTimes {I : Type*} [DecidableEq I] (w : Fin k → I) (r : I) : Finset (Fin k) :=
  univ.filter (fun i ↦ w i = r)

def shortTimes {I : Type*} [DecidableEq I] (J : ℕ) (w : Fin k → I) : Finset (Fin k) :=
  univ.filter (fun i ↦ (rowTimes w (w i)).card < J)

theorem shortTimes_filter_le {I : Type*} [DecidableEq I] (J : ℕ) (w : Fin k → I) (r : I) :
    ((shortTimes J w).filter (fun i ↦ w i=r)).card ≤ J := by
  by_cases hr : (rowTimes w r).card < J
  · refine (card_le_card ?_).trans hr.le
    exact fun i hi ↦ by simpa [rowTimes] using (mem_filter.mp hi).2
  · have he : (shortTimes J w).filter (fun i ↦ w i=r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht,he⟩ := mem_filter.mp hi
      have hlt := (mem_filter.mp ht).2
      apply hr
      simpa only [he] using hlt
    rw [he, card_empty];exact Nat.zero_le _

/-- Pull back uniform occurrence estimates for modular quadratic addresses along
an injective indexing of the occurrences of one row. -/
theorem countRow_mod {I : Type*} [DecidableEq I] {q : I → ℕ} {H : ℕ}
    (hH : 2≤H) (g : ∀ r, ZMod (q r) → Fin H) (w:Fin k → I) (v:Fin k → ℕ) (r:I)
    (b : Bool) {j : ℕ} (u : Fin j → Fin k) (hu : Function.Injective u)
    (hr : ∀ i, w (u i)=r)
    {A B C : ZMod (q r)}
    (hpoly : ∀ i, ((v (u i)): ZMod (q r))=A+B*(i.val:ZMod (q r))+C*(i.val:ZMod (q r))^2)
    (hrow : ∀ z:Fin H,z.val<2 → j ≤ 16*H*(univ.filter (fun i:Fin j ↦
          g r (A + B*(i.val:ZMod (q r))+C*(i.val:ZMod (q r))^2) = z)).card) :
    j ≤ 16*H*((rowTimes w r).filter
      (fun t ↦ ((g (w t) ((v t:ℕ):ZMod (q (w t)))).val == 0)=b)).card := by
  classical
  let z : Fin H := ⟨if b then 0 else 1, by split <;> omega⟩
  have hz : z.val<2 := by cases b <;> simp [z]
  refine (hrow z hz).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn u ?_ hu.injOn))
  intro i hi
  have hg := (mem_filter.mp hi).2
  simp only [Finset.mem_coe, mem_filter, rowTimes, mem_univ, true_and]
  rw [hr i, hpoly, hg]
  cases b <;> simp [z]

end Erdos138.Q
