import Submission.HeavyPivot

/-! # Pivot selection specialized to paths -/
open Finset Fintype
namespace Erdos571.HeavyPivot

open scoped Classical
noncomputable section

def second (j : ℕ) (hj : 0 < j) : Fin (j+1) := ⟨1, by omega⟩

private def stepEnds {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | l+1 => (stepEnds G x l).biUnion (fun v ↦ G.neighborFinset v)

private theorem stepEnds_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : ℕ) (hdeg : ∀ v, G.degree v ≤ D) (x : V) (l : ℕ) : #(stepEnds G x l) ≤ D^l := by
  classical
  induction l with
  | zero => simp [stepEnds]
  | succ l ih =>
    rw [stepEnds, pow_succ]
    apply (card_biUnion_le_card_mul _ _ D ?_).trans (Nat.mul_le_mul_right _ ih)
    intro u hu; simpa using hdeg u

private theorem path_end_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (l : ℕ) (p : Fin (l+1) → V)
    (hadj : ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) :
    p (Fin.last l) ∈ stepEnds G (p 0) l := by
  classical
  induction l with
  | zero => simp [stepEnds, Fin.last_zero]
  | succ l ih =>
    rw [stepEnds,mem_biUnion]
    let q (i : Fin (l+1)) := p i.castSucc
    have hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ) := fun i ↦ hadj i.castSucc
    refine ⟨q (Fin.last l), ih q hq, ?_⟩
    exact (G.mem_neighborFinset _ _).mpr (hadj (Fin.last l))

def loss (C L h : ℕ) : ℕ := 2*(C*L)*(4*(C*L))^(h+1)

theorem paths {V I : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (j : ℕ) (hj : 0 < j) (P : Finset I) (w : I → Fin (j+1) → V) (R : V → V → Prop)
    (D C L h : ℕ) (hD : 0 < D) (hC : 0 < C) (hL : 0 < L)
    (hd : 4*(C*L)*(h+1) ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (adj : ∀ p ∈ P, ∀ i : Fin j, G.Adj (w p i.castSucc) (w p i.succ))
    (rich : ∀ p ∈ P, R (w p 0) (w p (Fin.last j)))
    (fib : ∀ x a b, #(P.filter fun p ↦ w p (second j hj) = x ∧ w p 0 = a ∧ w p (Fin.last j) = b) ≤ L)
    (many : Fintype.card V * D^j ≤ C*#P) :
    ∃ (x u : V) (W : Fin h ↪ V) (Z : Finset V),
      G.Adj x u ∧ (∀ i, G.Adj x (W i)) ∧ (∀ i, W i ≠ u) ∧ Z.Nonempty ∧
      D^(j-1) ≤ loss C L h * #Z ∧
      (∀ z ∈ Z, R u z) ∧ (∀ i, ∀ z ∈ Z, R (W i) z) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let pos : Fin (r+2) := second (r+1) hj
  have hm (p) (hp : p ∈ P) : w p 0 ∈ G.neighborFinset (w p pos) ∧
      w p (Fin.last (r+1)) ∈ stepEnds G (w p pos) r ∧
      R (w p 0) (w p (Fin.last (r+1))) := by
    refine ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm (adj p hp 0)), ?_, rich p hp⟩
    exact path_end_mem G r (fun i ↦ w p i.succ) (fun i ↦ adj p hp i.succ)
  have hc x : #(G.neighborFinset x) ≤ D := by simpa using hdeg x
  obtain ⟨x,S,hSA,hs,Z,hZ,hnZ,hsZ⟩ := exists_rich_pivot P (fun p ↦ w p pos) (fun p ↦ w p 0)
    (fun p ↦ w p (Fin.last (r+1))) (fun v ↦ G.neighborFinset v) (fun x ↦ stepEnds G x r)
    R D (D^r) C L (h+1) hD (pow_pos hD _) hC hL hd hc (fun x ↦ stepEnds_card G D hdeg x r)
    hm fib (by simpa [pow_succ', Nat.mul_assoc] using many)
  let e : Fin (h+1) ≃ ↥S := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hs)).symm
  let lab : Fin (h+1) ↪ V := e.toEmbedding.trans (Function.Embedding.subtype fun v ↦ v ∈ S)
  have hmem (i : Fin (h+1)) : lab i ∈ S := (e i).property
  let W : Fin h ↪ V := (Fin.succEmb h).trans lab
  refine ⟨x,lab 0,W,Z, (G.mem_neighborFinset _ _).mp (hSA (hmem _)),
    fun i ↦ (G.mem_neighborFinset _ _).mp (hSA (hmem i.succ)), ?_, ?_, ?_, hsZ _ (hmem 0),
    fun i ↦ hsZ _ (hmem i.succ)⟩
  · exact fun i hi ↦ Fin.succ_ne_zero i (lab.injective hi)
  · by_contra! h; simp [h, hD.ne'] at hnZ
  · simpa [loss] using hnZ

end
end Erdos571.HeavyPivot
