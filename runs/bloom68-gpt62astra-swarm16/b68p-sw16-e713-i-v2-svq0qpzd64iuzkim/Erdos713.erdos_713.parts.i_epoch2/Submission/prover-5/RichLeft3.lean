import Submission.LeftScale3

/-! # Rare bag incidences through the most obstructive palette label

A valid witness bag can be *any* subset of the corresponding common neighbors.  The
count of such walks hitting a fixed label on the left arm is dominated by the unrestricted
palette-walk count.  In particular the `o(n^(7/2))` bound is uniform in the bags.
-/

namespace Erdos713.Rich

open Finset Filter SimpleGraph Diffuse

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
  (J : SimpleGraph V) [DecidableRel J.Adj] (bag : V → V → Finset V) (F : V → V → Finset W)

/-- Oriented spine `a-b`, two witness bags, and a marked dart `a-X` on the left. -/
def leftJ (A B : V) (w : W) : ℕ :=
  ∑ a, ∑ b, if J.Adj a b then ((bag A a).filter (fun x ↦ w ∈ F a x)).card * (bag B b).card else 0

omit [DecidableEq V] in
/-- The dart sum can be split first by the root, then by a vertex in its neighborhood. -/
private theorem dart_sum (f : V → V → ℕ) :
    ∑ t : J.Dart, f t.fst t.snd = ∑ a, ∑ x ∈ J.neighborFinset a, f a x := by
  let e : J.Dart ≃ Σ a, ↥(J.neighborFinset a) := {
    toFun := fun t ↦ ⟨t.fst, t.snd, (J.mem_neighborFinset _ _).mpr t.adj⟩
    invFun := fun p ↦ ⟨(p.1,p.2), (J.mem_neighborFinset _ _).mp p.2.2⟩
    left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
    right_inv := by rintro ⟨_,_,_⟩; rfl }
  rw [Fintype.sum_equiv e (fun t ↦ f t.fst t.snd) (fun p ↦ f p.1 p.2) (fun _ ↦ rfl), Fintype.sum_sigma]
  exact sum_congr rfl fun a _ ↦ sum_coe_sort (J.neighborFinset a) (f a)

omit [DecidableEq V] in
private theorem leftJ_factor (A B : V) (w : W) : leftJ J bag F A B w =
    ∑ a, ((bag A a).filter (fun x ↦ w ∈ F a x)).card * ∑ b ∈ J.neighborFinset a, (bag B b).card := by
  apply sum_congr rfl
  intro a _
  have he : univ.filter (J.Adj a) = J.neighborFinset a := by ext; simp
  rw [mul_sum, ← he, sum_filter]

/-- A bag-constrained left-arm count never exceeds the corresponding unrestricted marked count. -/
theorem leftJ_le_labeled (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    (A B : V) (w : W) : leftJ J bag F A B w ≤
    labeledCount J univ (fun t : J.Dart ↦ (t.snd,t.fst)) (fun t ↦ F t.fst t.snd) A B w := by
  classical
  rw [labeledCount_eq_neighborSum, sum_filter, carrying, sum_filter]
  dsimp only
  rw [dart_sum J (fun a x ↦ if w ∈ F a x then if J.Adj A x then
    ∑ b ∈ J.neighborFinset a, Fintype.card (J.commonNeighbors b B) else 0 else 0), leftJ_factor]
  refine sum_le_sum fun a _ ↦ ?_
  let C := (J.neighborFinset a).filter fun x ↦ w ∈ F a x ∧ J.Adj A x
  have hleft : ((bag A a).filter (fun x ↦ w ∈ F a x)).card ≤ C.card := by
    apply card_le_card
    exact fun x hx ↦ mem_filter.mpr ⟨(J.mem_neighborFinset a x).mpr
      (hbag A a x (mem_filter.mp hx).1).2, (mem_filter.mp hx).2, (hbag A a x (mem_filter.mp hx).1).1⟩
  have hright (b : V) : (bag B b).card ≤ Fintype.card (J.commonNeighbors b B) := by
    rw [← Set.toFinset_card]
    exact card_le_card fun x hx ↦ Set.mem_toFinset.mpr ((J.mem_commonNeighbors).mpr
      ⟨(hbag B b x hx).2, (hbag B b x hx).1⟩)
  refine (Nat.mul_le_mul hleft (sum_le_sum fun b _ ↦ hright b)).trans_eq ?_
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  simp only [C, sum_filter]
  exact sum_congr rfl fun x _ ↦ by split_ifs <;> tauto

/-- A small-on-average bound uniform over all bag selections and labels in bounded-load
palettes. Includes an unbounded finite type of labels and allows an arbitrary suborder `|V| ≤ n`. -/
theorem eventually_leftJ.{u,v} (h P : ℕ) {K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ K * Real.sqrt n →
      ∀ {W : Type v} [Fintype W] [DecidableEq W] (bag : V → V → Finset V) (F : V → V → Finset W),
        (∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x) →
        (∀ t : J.Dart, (F t.fst t.snd).card ≤ P) → (∀ w,
          ((univ.filter (fun t : J.Dart ↦ w ∈ F t.fst t.snd)).card : ℝ) ≤ L * Real.sqrt n) →
        ((∑ A : V, ∑ B : V, univ.sup (leftJ J bag F A B) : ℕ) : ℝ) ≤ ε * (n : ℝ)^3 * Real.sqrt n := by
  filter_upwards [eventually_labeled.{u,u,v} h P hK hL he] with n hn V _ _ J _ hV hf hd W _ _ bag F hbag hp hl
  let dst (t : J.Dart) := (t.snd,t.fst)
  let pal (t : J.Dart) := F t.fst t.snd
  have hS : (univ : Finset J.Dart).card ≤ n * J.maxDegree := by
    rw [card_univ, J.dart_card_eq_sum_degrees]
    calc
      _ ≤ ∑ _ : V, J.maxDegree := sum_le_sum (fun a _ ↦ J.degree_le_maxDegree a)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right J.maxDegree hV
  refine le_trans ?_ (hn J hV hf hd univ dst pal hS (fun t _ ↦ hp t) hl)
  exact_mod_cast sum_le_sum (fun A _ ↦ sum_le_sum fun B _ ↦
    Finset.sup_mono_fun (fun w _ ↦ leftJ_le_labeled J bag F hbag A B w))

end Erdos713.Rich
