import Submission.Erdos571.DualCensus
import Submission.Erdos571.DualTrace

/-! Costs of two specified tests on an indexed closed walk. Vertex and edge
collisions are both represented by replacing two letters of the adjacency
word. For edge marks the endpoint case of `MarkMoment` suffices. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
namespace Census

lemma word_twoSlots {α : Type*} [Monoid α] {n : ℕ} {i j : Fin n} (hij : i < j) (A T : α) :
    word (fun t ↦ if t = i ∨ t = j then T else A) =
      A^i.val * T * A^(j.val-1-i.val) * T * A^(n-1-j.val) := by
  rw [word_cut _ j]
  let i' : Fin j.val := ⟨i.val, hij⟩
  have pre (t : Fin j.val) (h : t.val < n) :
      ((⟨t.val,h⟩ : Fin n) = i ∨ (⟨t.val,h⟩ : Fin n) = j) ↔ t = i' := by
    simp only [Fin.ext_iff]; change (t.val = i.val ∨ t.val = j.val) ↔ t.val = i.val; omega
  have post (t : Fin (n-1-j.val)) (h : j.val+(t.val+1) < n) :
      ¬ ((⟨j.val+(t.val+1),h⟩ : Fin n) = i ∨ (⟨j.val+(t.val+1),h⟩ : Fin n) = j) := by
    simp only [Fin.ext_iff]; omega
  simp only [pre, post, if_false, or_true, if_true, word_const, word_oneSlot, i']

variable {V M : Type} [Fintype V] (H : Host V M)

/-- Closed routes at `x` passing the same step test `S` in slots `i,j`.
In particular a source-vertex test gives a vertex collision. -/
def fixed {n : ℕ} (i j : Fin n) (S : V → V → Prop) (x : V) : Finset (Route V n) :=
  (routes H n x x).filter (fun p ↦ S (p i.castSucc) (p i.succ) ∧ S (p j.castSucc) (p j.succ))

lemma mem_fixed_iff {n : ℕ} (i j : Fin n) (S : V → V → Prop) (x : V) (r : Route V n) :
    r ∈ fixed H i j S x ↔ r ∈ routes H n x x ∧ S (r i.castSucc) (r i.succ) ∧ S (r j.castSucc) (r j.succ) :=
  mem_filter

lemma fixed_trace {n : ℕ} {i j : Fin n} (hij : i < j) (S : V → V → Prop) :
    let A := adjM H
    let T := stepM (fun u v ↦ H.G.Adj u v ∧ S u v)
    (∑ x, ((fixed H i j S x).card : ℝ)) =
      (T * A^(j.val-1-i.val) * T * A^(n-1-j.val+i.val)).trace := by
  dsimp only
  let A := adjM H
  let T := stepM (fun u v ↦ H.G.Adj u v ∧ S u v)
  let R (t : Fin n) (u v : V) := H.G.Adj u v ∧ ((t = i ∨ t = j) → S u v)
  have hset (x : V) : fixed H i j S x = univ.filter (accepts R x x) := by
    unfold fixed routes; rw [filter_filter]; apply filter_congr; intro p _
    simp only [accepts, adjRoute, R, forall_and, or_imp, forall_eq]; tauto
  have hM (t : Fin n) : stepM (R t) = if t = i ∨ t = j then T else A := by
    ext u v; by_cases ht : t = i ∨ t = j <;> simp [stepM, R, ht, A, T, adjM, SimpleGraph.adjMatrix_apply]
  simp_rw [hset, card_path_word, hM, word_twoSlots hij]
  change (A^i.val * T * A^(j.val-1-i.val) * T * A^(n-1-j.val)).trace = _
  rw [show A^i.val * T * A^(j.val-1-i.val) * T * A^(n-1-j.val) =
    A^i.val * (T * A^(j.val-1-i.val) * T * A^(n-1-j.val)) by simp only [mul_assoc],
    Matrix.trace_mul_comm, pow_add]; simp only [A, T, mul_assoc]

/-- The count with equal vertices at two distinct cyclic slots. No positive
minimum degree assumption is needed. The duplicate final vertex is not a slot. -/
theorem fixed_vertex_le {k : ℕ} {i j : Fin (k+k)} (hij : i < j) {D : ℝ}
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) :
    (∑ z : V, ∑ x, ((fixed H i j (fun u _ ↦ u = z) x).card : ℝ)) ≤ D * W H (k-1) := by
  let A := adjM H
  let p := j.val-1-i.val
  let q := k+k-1-j.val+i.val
  have hT (z : V) : stepM (fun u v ↦ H.G.Adj u v ∧ u = z) = Matrix.single z z 1 * A := by
    ext u v; by_cases hu : u = z
    · subst u; rw [Matrix.single_mul_apply_same]; simp [stepM, A, adjM]
    · simp [stepM, hu]
  have cost (z : V) : (∑ x, ((fixed H i j (fun u _ ↦ u = z) x).card : ℝ)) =
      (A^(1+p)) z z * (A^(1+q)) z z := by
    rw [fixed_trace H hij, hT]
    change (Matrix.single z z 1 * A * A^p * (Matrix.single z z 1 * A) * A^q).trace = _
    have h : Matrix.single z z 1 * A * A^p * (Matrix.single z z 1 * A) * A^q =
        Matrix.single z z 1 * A^(1+p) * Matrix.single z z 1 * A^(1+q) := by
      simp only [pow_add, pow_one, mul_assoc]
    rw [h]; simp [Matrix.single_mul_mul_single, Matrix.trace_single_mul, smul_eq_mul]
  simp_rw [cost]; apply vertex_trace_le H hD (by omega) (by omega); dsimp [p,q]; omega

end Census

variable {V M : Type} [Fintype V] [Fintype M] (H : Host V M)

/-- Moving powers to the endpoint puts the arbitrary two-mark trace under
the *given* square moment; bounded edge lists need not be assumed separately. -/
theorem mark_trace_of_markMoment {b B s p q : ℕ} {D : ℝ} (hm : MarkMoment H D b B)
    (hs : p+q = 2*s) :
    (∑ c, (markM H c * (adjM H)^p * markM H c * (adjM H)^q).trace) ≤ (b:ℝ)*B*D*W H s := by
  apply (mark_trace_le_trace_markSquare H p q s hs).trans
  have hh := hm s 0
  rw [μmark_sum_sq_trace H (markFormula H)] at hh
  simpa only [Fin.val_zero, mul_zero, pow_zero, mul_one, Nat.sub_zero, markSquare,
    Finset.sum_mul, Matrix.trace_sum, sq] using hh

namespace Census
/-- Sum over *witness* marks; thus this bounds the event that the two lists
are not disjoint, even if several marks witness a single clash. -/
theorem fixed_mark_le {k b B : ℕ} {i j : Fin (k+k)} (hij : i < j) {D : ℝ}
    (hm : MarkMoment H D b B) :
    (∑ c : M, ∑ x, ((fixed H i j (fun u v ↦ c ∈ H.marks u v) x).card : ℝ)) ≤
      (b:ℝ)*B*D*W H (k-1) := by
  have ht (c : M) : stepM (fun (u v : V) ↦ H.G.Adj u v ∧ c ∈ H.marks u v) = markM H c := by
    ext u v; simp [stepM, markM]
  simp_rw [fixed_trace H hij, ht]
  exact mark_trace_of_markMoment H (p := j.val-1-i.val) (q := k+k-1-j.val+i.val)
    (s := k-1) hm (by omega)
end Census

end
end E571Work.Dual
