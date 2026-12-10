import Submission.CKPacking
import Submission.CKPath
import Submission.CKLayer

/-! Rich endpoint pairs, used for choosing a neighbor in a reachability
layer and for simultaneously linking many pairs by paths. -/
namespace Erdos571.CK
open Finset SimpleGraph
open scoped Classical
variable {V E : Type*} [Fintype V]

/-- An endpoint pair is rich if its joining paths can avoid a budget of
internally forbidden vertices. -/
def Oracle (G : SimpleGraph V) (j : ℕ) (x y : V) (M : ℕ) : Prop :=
  ∀ F : Finset V, #F ≤ M → ∃ q ∈ between (seqPaths G j) x y, Disjoint (inner q) F

lemma Oracle.penultimate_bound {G : SimpleGraph V} {x y : V} {j M : ℕ}
    (hj : 2 ≤ j) (h : Oracle G j x y M) : M ≤ #((layer G x (j-1)).filter (G.Adj y)) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : 0 < k := by omega
  rw [Nat.succ_sub_one]
  refine Packing.card_ge_of_avoid (fun p ↦ p ∈ between (seqPaths G (k+1)) x y) inner M (fun F hF ↦ h F hF.le) _ ?_
  intro p hp
  have ⟨hc,hx,hy⟩ := mem_between.mp hp
  have hchain := (mem_seqPaths.mp hc).2
  let i := (Fin.last k).castSucc
  have ⟨hz,hadj⟩ := penultimate_mem_layer p hchain
  refine ⟨p i, mem_inner.mpr ⟨i, hk, Nat.lt_succ_self k, rfl⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · simpa only [hx] using hz
  · simpa only [hy] using hadj.symm

/-- Connect a finite family of endpoint pairs with independent paths,
avoiding all nominated vertices in their interiors. -/
theorem choose_oracle_links [Fintype E] (G : SimpleGraph V) (j M : ℕ)
    (x y : E → V) (blocked : Finset V)
    (hM : #blocked + Fintype.card E * (j+1) ≤ M) (h : ∀ e, Oracle G j (x e) (y e) M) :
    ∃ f : E → Word V j, (∀ e, f e ∈ between (seqPaths G j) (x e) (y e)) ∧
      (∀ e, Disjoint (inner (f e)) blocked) ∧ Pairwise fun e e' ↦ Disjoint (inner (f e)) (inner (f e')) := by
  classical
  apply Packing.choose_disjoint (fun e p ↦ p ∈ between (seqPaths G j) (x e) (y e)) (fun _ p ↦ inner p) blocked (j+1) (M+1)
  · exact fun e p _ ↦ card_inner_le p
  · omega
  · exact fun e F hF ↦ h e F (Nat.le_of_lt_succ hF)
end Erdos571.CK
