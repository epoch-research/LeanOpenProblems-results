import Submission.Erdos571.DualTraceWalk

/-! Path census for an arbitrary word of edge predicates. Adjacency in every
slot gives `WalkFormula`; replacing one adjacency by marked adjacency gives
`MarkFormula`. No simplicity condition or degree hypothesis enters here. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical

namespace Census
variable {V : Type} [Fintype V]

/-- Transition matrix of an allowed step. -/
def stepM (R : V → V → Prop) : Matrix V V ℝ := fun x y ↦ if R x y then 1 else 0

/-- Ordered product of a word of matrices (or any monoid elements). -/
def word {α : Type*} [Monoid α] {n : ℕ} (f : Fin n → α) : α := (List.ofFn f).prod

@[simp] lemma word_const {α : Type*} [Monoid α] (n : ℕ) (A : α) :
    word (fun _ : Fin n ↦ A) = A^n := by simp [word, List.ofFn_const]

private lemma cut_aux {α : Type*} [Monoid α] {n a b : ℕ} (h : n = a+(b+1)) (f : Fin n → α) :
    word f = word (fun t : Fin a ↦ f ⟨t.val, by omega⟩) * f ⟨a, by omega⟩ *
      word (fun t : Fin b ↦ f ⟨a+(t.val+1), by omega⟩) := by
  subst n
  rw [word, List.ofFn_add, List.prod_append, List.ofFn_succ, List.prod_cons, mul_assoc]
  rfl

lemma word_cut {α : Type*} [Monoid α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    word f = word (fun t : Fin i.val ↦ f ⟨t.val, by omega⟩) * f i *
      word (fun t : Fin (n-1-i.val) ↦ f ⟨i.val+(t.val+1), by omega⟩) :=
  cut_aux (a := i.val) (b := n-1-i.val) (by omega) f

lemma word_oneSlot {α : Type*} [Monoid α] {n : ℕ} (i : Fin n) (A T : α) :
    word (fun t ↦ if t = i then T else A) = A^i.val * T * A^(n-1-i.val) := by
  rw [word_cut _ i]
  have pre (t : Fin i.val) : (⟨t.val, by omega⟩ : Fin n) ≠ i := by
    intro h; exact t.isLt.ne (congrArg Fin.val h)
  have post (t : Fin (n-1-i.val)) (ht : i.val+(t.val+1) < n) : (⟨i.val+(t.val+1), ht⟩ : Fin n) ≠ i := by
    intro h; have he : i.val+(t.val+1) = i.val := congrArg Fin.val h; omega
  simp only [pre, post, if_false, if_true, word_const]

/-- The actual tuple satisfies its endpoint and per-slot tests. -/
def accepts {n : ℕ} (R : Fin n → V → V → Prop) (x y : V) (p : Route V n) : Prop :=
  (∀ i, R i (p i.castSucc) (p i.succ)) ∧ p 0 = x ∧ p (Fin.last n) = y

/-- Enumeration of `Fin (n+1) → V` with arbitrary slot tests. -/
theorem path_word {n : ℕ} (R : Fin n → V → V → Prop) (x y : V) :
    (∑ p : Route V n, if accepts R x y p then (1:ℝ) else 0) =
      word (fun t ↦ stepM (R t)) x y := by
  induction n generalizing x y with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    change (∑ v : V, if accepts R x y (fun _ ↦ v) then (1:ℝ) else 0) = _
    simp only [accepts, Fin.forall_fin_zero, true_and, word, List.ofFn_zero, List.prod_nil,
      Matrix.one_apply, ite_and, sum_ite_eq', mem_univ, if_true]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+2) ↦ V)).sum_comp, Fintype.sum_prod_type]
    have hcons (u : V) (q : Route V n) :
        accepts R x y (Fin.cons u q) ↔ u = x ∧ R 0 u (q 0) ∧
          (∀ i : Fin n, R i.succ (q i.castSucc) (q i.succ)) ∧ q (Fin.last n) = y := by
      simp only [accepts, Fin.forall_fin_succ, Fin.castSucc_zero, Fin.cons_zero,
        Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]; tauto
    change (∑ u, ∑ q : Route V n, if accepts R x y (Fin.cons u q) then (1:ℝ) else 0) = _
    simp only [hcons, ite_and, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true]
    simp only [word, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    change _ = ∑ z, stepM (R 0) x z * word (fun t : Fin n ↦ stepM (R t.succ)) z y
    simp_rw [← ih (fun t : Fin n ↦ R t.succ), mul_sum]; rw [sum_comm (f := fun (z : V) (q : Route V n) ↦ stepM (R 0) x z * _)]
    apply sum_congr rfl; intro q _
    have h (z : V) : stepM (R 0) x z * (if accepts (fun t ↦ R t.succ) z y q then (1:ℝ) else 0) =
        if z = q 0 then (if R 0 x (q 0) then
          (if (∀ i : Fin n, R i.succ (q i.castSucc) (q i.succ)) ∧ q (Fin.last n) = y then 1 else 0) else 0) else 0 := by
      by_cases he : z = q 0
      · subst z; by_cases hR : R 0 x (q 0) <;> simp [accepts, stepM, hR]
      · simp [accepts, he, Ne.symm he]
    simp_rw [h]; simp [ite_and]

/-- Cardinality form, convenient for filtered route sets. -/
theorem card_path_word {n : ℕ} (R : Fin n → V → V → Prop) (x y : V) :
    (((univ : Finset (Route V n)).filter (accepts R x y)).card : ℝ) =
      word (fun t ↦ stepM (R t)) x y := by rw [← sum_boole]; exact path_word R x y

end Census

variable {V M : Type} [Fintype V] (H : Host V M)

/-- The usual power counts precisely `routes`, including length zero. -/
theorem walkFormula : WalkFormula H := by
  intro n x y
  have hr : routes H n x y = univ.filter (Census.accepts (fun _ ↦ H.G.Adj) x y) :=
    filter_congr (fun _ _ ↦ Iff.rfl)
  rw [μ, hr, Census.card_path_word, Census.word_const]; rfl

/-- Specify one edge and one mark, with no restriction on the other edges. -/
theorem markFormula : MarkFormula H := by
  intro n i x y c
  let R (t : Fin n) (u v : V) := H.G.Adj u v ∧ (t = i → c ∈ H.marks u v)
  have hr : (routes H n x y).filter (fun p ↦ c ∈ lab H p i) = univ.filter (Census.accepts R x y) := by
    unfold routes; rw [filter_filter]; apply filter_congr; intro p _
    simp only [Census.accepts, adjRoute, lab, R,
      forall_and, forall_eq, and_assoc]; tauto
  have hM (t : Fin n) : Census.stepM (R t) = if t = i then markM H c else adjM H := by
    ext u v; by_cases ht : t = i <;> simp [Census.stepM, R, ht, markM, adjM, SimpleGraph.adjMatrix_apply]
  rw [μmark, hr, Census.card_path_word]; simp_rw [hM]; rw [Census.word_oneSlot]

/-- The bipartition splits the positive-length closed-walk census exactly in
half. Rotating the root by one edge exchanges the two sides. -/
theorem μ_sum_sq_side {k : ℕ} (hk : 0 < k) :
    (∑ x ∈ univ.filter (fun x ↦ H.side x = true), ∑ y, μ H k x y ^ 2) = W H k / 2 := by
  let A := adjM H
  let P := A^(2*k-1)
  have ha : A.IsSymm := adjM_isSymm H
  have hp : P.IsSymm := ha.pow _
  have row (x : V) : (∑ y, μ H k x y ^ 2) = ∑ z, A x z * P z x := by
    calc _ = (A^(k+k)) x x := by
            simp_rw [walkFormula H k]; rw [pow_add, Matrix.mul_apply]
            apply sum_congr rfl; intro y _; rw [sq, (ha.pow k).apply x y]
         _ = _ := by rw [show k+k = 1+(2*k-1) by omega, pow_add, pow_one]; rfl
  have swap (x z : V) : (if H.side x = true then A x z * P z x else 0) =
      (if H.side z = false then A z x * P x z else 0) := by
    by_cases he : H.G.Adj x z
    · have h := H.proper he; rw [ha.apply z x, hp.apply x z]
      cases hx : H.side x <;> cases hz : H.side z <;> simp_all
    · have he' : ¬ H.G.Adj z x := fun h ↦ he h.symm
      simp [A, adjM, SimpleGraph.adjMatrix_apply, he, he']
  have sides : (∑ x ∈ univ.filter (fun x ↦ H.side x = true), ∑ y, μ H k x y ^ 2) =
      ∑ x ∈ univ.filter (fun x ↦ H.side x = false), ∑ y, μ H k x y ^ 2 := by
    simp_rw [row, sum_filter, ite_sum_zero]; simp_rw [swap]; exact sum_comm
  have total : W H k = (∑ x ∈ univ.filter (fun x ↦ H.side x = true), ∑ y, μ H k x y ^ 2) +
      ∑ x ∈ univ.filter (fun x ↦ H.side x = false), ∑ y, μ H k x y ^ 2 := by
    rw [← μ_sum_sq H (walkFormula H), sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro x _; cases H.side x <;> simp
  linarith

end
end E571Work.Dual
