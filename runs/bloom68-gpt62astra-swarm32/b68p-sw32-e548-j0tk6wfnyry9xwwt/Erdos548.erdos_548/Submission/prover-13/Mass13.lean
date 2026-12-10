import Submission.Kernel13
import Submission.Root13
import Submission.Forest13

/-! The blocked mass of a rooted tree summed over the darts of its host graph. -/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos548.Mass13
open Kernel13 Root13
variable {W V : Type*} [Fintype W] (G : SimpleGraph W)

def Xuv (u v : W) := (univ.erase u).erase v

def mass (P : W → Finset W → Prop) : ℚ :=
  ∑ u : W, ∑ v ∈ G.neighborFinset u, tau (Xuv u v) (P u)

lemma reverse_mass (P : W → Finset W → Prop) :
    (∑ u : W, ∑ v ∈ G.neighborFinset u, tau (Xuv u v) (P v)) = mass G P := by
  simp only [mass, G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  rw [G.adj_comm v u, show Xuv v u = Xuv u v from erase_right_comm]

/-- Adding one new parent to a rooted branch costs at most one unit per host vertex. -/
theorem mass_unary {P R : W → Finset W → Prop}
    (hr : ∀ u, Monotone (R u))
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ Xuv u v, P v S → R u (insert v S)) :
    mass G R ≤ Fintype.card W + mass G P := by
  have local_bound (u : W) : (∑ v ∈ G.neighborFinset u, tau (Xuv u v) (R u)) ≤
      1 + ∑ v ∈ G.neighborFinset u, tau (Xuv u v) (P v) := by
    let X : Finset W := univ.erase u
    let d (v : W) : ℚ := tau (Xuv u v) (R u) - tau (Xuv u v) (fun S => R u (insert v S))
    have dpos (v : W) : 0 ≤ d v := sub_nonneg.mpr <| tau_mono _
      fun S _ hs => hr u (subset_insert v S) hs
    have dsum : (∑ v ∈ G.neighborFinset u, d v) ≤ 1 := by
      have hs : G.neighborFinset u ⊆ X := fun v hv => mem_erase.mpr
        ⟨((G.mem_neighborFinset u v).mp hv).ne.symm, mem_univ _⟩
      exact (sum_le_sum_of_subset_of_nonneg hs fun v _ _ => dpos v).trans (pivot X (R u))
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (d v + tau (Xuv u v) (P v)) := by
        apply sum_le_sum; intro v hv
        have hi := tau_mono (Xuv u v) (hglue u v ((G.mem_neighborFinset u v).mp hv))
        dsimp [d]; linarith
      _ ≤ _ := by rw [sum_add_distrib]; gcongr
  calc
    mass G R ≤ ∑ u : W, (1 + ∑ v ∈ G.neighborFinset u, tau (Xuv u v) (P v)) :=
      sum_le_sum fun u _ => local_bound u
    _ = _ := by rw [sum_add_distrib, reverse_mass]; simp

/-- On a common root, the blocked mass is subadditive under gluing. -/
theorem mass_merge {P Q R : W → Finset W → Prop}
    (hglue : ∀ u, ∀ A B : Finset W, Disjoint A B → P u A → Q u B → R u (A∪B)) :
    mass G R ≤ mass G P + mass G Q := by
  simp only [mass, ← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact tau_glue (Xuv u v) (fun A _ B _ hd hp hq => hglue u A B hd hp hq)

/-- A forest of `s` vertices, with its root prescribed and an adjacent parent blocked,
contributes at most `s−1` units of mass per host vertex. -/
theorem forest_bound (T : SimpleGraph V) (hT : T.IsAcyclic) (U : Finset V) (r : V) (hr : r ∈ U) :
    mass G (Fits T G U r) ≤ ((U.card:ℚ)-1) * Fintype.card W := by
  apply Forest13.forest_induction T hT
    (fun S root => mass G (Fits T G S root) ≤ ((S.card:ℚ)-1) * Fintype.card W) _ _ _ U r hr
  · intro a
    simp [mass, tau_true _ (fun _ _ => (single : Fits T G {a} a _ _))]
  · intro B a b ha hb hn hi
    have hu := mass_unary (P := Fits T G B b) (R := Fits T G (insert a B) a) G
      (fun u _ _ hS h => h.mono hS) (fun u v huv S hs h => addRoot ha hb hn huv
       (fun hx => (by simp [Xuv] : u ∉ Xuv u v) (hs hx)) h)
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith
  · intro A B a ha hb hab hn hp hq
    have hg := mass_merge (P := Fits T G A a) (Q := Fits T G B a) (R := Fits T G (A∪B) a) G
      (fun u x y hd hx hy => Root13.merge ha hb hab hn hd hx hy)
    have hc := card_union_add_card_inter A B
    rw [hab, card_singleton] at hc
    have hc' : ((A∪B).card:ℚ)+1=A.card+B.card := by exact_mod_cast hc
    rw [show ((A∪B).card:ℚ)-1 = ((A.card:ℚ)-1)+(B.card-1) by linarith, add_mul]
    linarith

lemma mass_full {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ Xuv u v, ¬P u S) :
    mass G P = 2 * (G.edgeSet.ncard : ℚ) := by
  have hfull (u : W) : (∑ v ∈ G.neighborFinset u, tau (Xuv u v) (P u)) = (G.degree u : ℚ) := by
    calc
      _ = ∑ _v ∈ G.neighborFinset u, (1 : ℚ) := sum_congr rfl fun v hv =>
        tau_false _ (hP u v ((G.mem_neighborFinset u v).mp hv))
      _ = _ := by simp
  have e : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp only [mass, hfull, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, e, Nat.cast_mul, Nat.cast_ofNat]

end Erdos548.Mass13
