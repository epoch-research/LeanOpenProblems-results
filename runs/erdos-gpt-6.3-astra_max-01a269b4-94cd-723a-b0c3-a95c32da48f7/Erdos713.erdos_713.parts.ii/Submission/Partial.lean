import Submission.Moments
import Submission.Sampling

/-!
## Sampling vertices in the presence of short lists of partial copies

A list entry prescribes a set of vertices and one edge to delete when this whole
set occurs. A single entry may block arbitrarily many copies. In particular,
a list of partial maps on `k` vertices of `H` which include an edge can be
charged at cost `p^k` per map, no matter how many extensions they have to `H`.
-/

open Finset SimpleGraph Filter Asymptotics Topology

namespace Erdos713
noncomputable section

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    {p : ℝ} {q : ℕ} {H : SimpleGraph (Fin q)}
    {G : SimpleGraph V} [DecidableRel G.Adj]

def Covers (H : SimpleGraph (Fin q)) (G : SimpleGraph V) (B : I → Finset V) (e : I → Sym2 V) : Prop :=
  ∀ f : H.Copy G, ∃ i, B i ⊆ univ.image f ∧ ∃ u v, H.Adj u v ∧ e i = s(f u, f v)

variable {B : I → Finset V} {e : I → Sym2 V}

lemma Covers.inside (h : Covers H G B e) (S : Finset V) :
    (G.edgeFinset.filter fun z => z.toFinset ⊆ S).card ≤
      extremalNumber S.card H + (univ.filter fun i => B i ⊆ S).card := by
  let T := univ.filter fun i => B i ⊆ S
  let D := T.image e
  let R := G.deleteEdges ↑D
  have hf : H.Free (R.induce (S : Set V)) := by
    rintro ⟨g⟩
    let f : H.Copy G := (Copy.ofLE R G (deleteEdges_le _)).comp ((Copy.induce R _).comp g)
    obtain ⟨i, hi, u, v, huv, he⟩ := h f
    have hit : i ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, hi.trans ?_⟩
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact (g a).property
    have hadj : R.Adj (f u) (f v) := induce_adj.mp (g.toHom.map_adj huv)
    exact (deleteEdges_adj.mp hadj).2 (show s(f u, f v) ∈ D from
      mem_image.mpr ⟨i,hit,he⟩)
  have hb := card_edgeFinset_le_extremalNumber hf
  have hs : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [hs, ← card_filter_edgeFinset_toFinset_subset S] at hb
  let E := G.edgeFinset.filter fun z => z.toFinset ⊆ S
  have he : E \ D ⊆ R.edgeFinset.filter fun z => z.toFinset ⊆ S := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
    obtain ⟨hz, hs⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, hs⟩
    rw [show R = G.deleteEdges ↑D from rfl, edgeSet_deleteEdges]
    exact ⟨mem_edgeFinset.mp hz,hn⟩
  have hc : D.card ≤ T.card := card_image_le
  exact (Nat.sub_le_iff_le_add.mp ((le_card_sdiff D E).trans
    ((card_le_card he).trans hb))).trans (Nat.add_le_add_left hc _)

lemma wt_edges (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    ∑ S ∈ (univ : Finset V).powerset,
      wt univ p S * ((G.edgeFinset.filter fun z => z.toFinset ⊆ S).card : ℝ) =
        G.edgeFinset.card * p^2 := by
  have ht (S : Finset V) :
      wt univ p S * ((G.edgeFinset.filter fun z => z.toFinset ⊆ S).card : ℝ) =
        ∑ z ∈ G.edgeFinset, (if z.toFinset ⊆ S then wt univ p S else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [ht]
  rw [sum_comm]
  have he (z : Sym2 V) (hz : z ∈ G.edgeFinset) :
      ∑ S ∈ (univ : Finset V).powerset, (if z.toFinset ⊆ S then wt univ p S else 0) = p^2 := by
    rw [wt_sum _ _ _ (subset_univ _), z.card_toFinset_of_not_isDiag (not_isDiag_of_mem_edgeFinset hz)]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

lemma Covers.sampling (h : Covers H G B e) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    G.edgeFinset.card * p^2 ≤
      (∑ S ∈ (univ : Finset V).powerset, wt univ p S * extremalNumber S.card H) +
        ∑ i, p^(B i).card := by
  rw [← wt_edges]
  calc
    _ ≤ ∑ S ∈ (univ : Finset V).powerset, (wt univ p S * extremalNumber S.card H +
        ∑ i, if B i ⊆ S then wt univ p S else 0) := by
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (wt univ p S), ← mul_add]
      have hn : 0 ≤ 1 - p := sub_nonneg.mpr hp'
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.inside S) (by unfold wt; positivity)
    _ = _ := by
      rw [sum_add_distrib, sum_comm (s := (univ : Finset V).powerset)]
      simp_rw [wt_sum univ p _ (subset_univ _)]

/-- A second type of list marks a vertex of the copy. This time, charge
the probability of seeing the prescribed set times the expected number
of retained edges to vertices *outside* that set, at the marked vertex. -/
lemma sampling_mixed {W : J → Finset V} {x : J → V}
    (h : ∀ f : H.Copy G, (∃ i, B i ⊆ univ.image f ∧ ∃ u v, H.Adj u v ∧ e i = s(f u, f v)) ∨
      ∃ j, W j ⊆ univ.image f ∧ ∃ u v, H.Adj u v ∧ x j = f u ∧ f v ∉ W j)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    G.edgeFinset.card * p^2 ≤
      (∑ S ∈ (univ : Finset V).powerset, wt univ p S * extremalNumber S.card H) +
        ((∑ i, p^(B i).card) + ∑ j, (G.degree (x j) : ℝ) * p^((W j).card + 1)) := by
  let T (j : J) := G.neighborFinset (x j) \ W j
  let K := Σ j, ↥(T j)
  let b : I ⊕ K → Finset V := Sum.elim B (fun k => insert k.2.val (W k.1))
  let z : I ⊕ K → Sym2 V := Sum.elim e (fun k => s(x k.1, k.2.val))
  have hc : Covers H G b z := by
    intro f
    rcases h f with ⟨i,hi,he⟩|⟨j,hj,u,v,huv,hx,hn⟩
    · exact ⟨.inl i,hi,he⟩
    have hy : f v ∈ T j := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (hx.symm ▸ f.toHom.map_adj huv),hn⟩
    refine ⟨.inr ⟨j, f v, hy⟩, insert_subset (mem_image_of_mem f (mem_univ v)) hj,
      u, v, huv, ?_⟩
    change s(x j, f v) = _
    rw [hx]
  refine (hc.sampling hp hp').trans (add_le_add le_rfl ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  have he (y : T j) : p^(b (.inr ⟨j,y⟩)).card = p^((W j).card + 1) := by
    exact congrArg (p ^ ·) (card_insert_of_notMem (mem_sdiff.mp y.property).2)
  simp_rw [he, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card sdiff_subset

omit [Fintype V] in
lemma wt_second_moment (A : Finset V) (hp : 0 ≤ p) :
    ∑ S ∈ A.powerset, wt A p S * (S.card : ℝ)^2 ≤
      (∑ S ∈ A.powerset, wt A p S) * ((A.card * p)^2 + 2 * (A.card * p)) := by
  have e (S : Finset V) (hs : S ∈ A.powerset) :
      wt A p S * (S.card : ℝ)^2 =
        ∑ x ∈ A, ∑ y ∈ A, if ({x,y} : Finset V) ⊆ S then wt A p S else 0 := by
    have h (x y : V) : (if ({x,y} : Finset V) ⊆ S then wt A p S else 0) =
        (if x ∈ S then if y ∈ S then wt A p S else 0 else 0) := by
      by_cases hx : x ∈ S <;> simp [insert_subset_iff,hx]
    have hS : A.filter (· ∈ S) = S := by
      ext y
      exact mem_filter.trans ⟨And.right, fun hy => ⟨mem_powerset.mp hs hy, hy⟩⟩
    simp_rw [h, sum_ite_irrel, sum_const_zero, ← sum_filter, hS, sum_const, nsmul_eq_mul]
    ring
  have h (x : V) (hx : x ∈ A) : ∑ y ∈ A,
      ∑ S ∈ A.powerset, (if ({x,y} : Finset V) ⊆ S then wt A p S else 0) =
        A.card * p^2 + (p - p^2) := by
    have he (y : V) (hy : y ∈ A) : ∑ S ∈ A.powerset,
        (if ({x,y} : Finset V) ⊆ S then wt A p S else 0) =
          p^2 + (if x = y then p-p^2 else 0) := by
      rw [wt_sum A p {x,y} (by simp [insert_subset_iff,hx,hy])]
      by_cases he : x = y <;> simp [he]
    rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem _ _ _ hx]
  rw [sum_congr rfl e, sum_comm]
  simp_rw [sum_comm (s := A.powerset)]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, wt_total, one_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sq_nonneg p)]

/-- If a graph admits a cover by exceptional partial copies, either its
sampled density obeys the sharp power law or the lists have large total cost. -/
lemma sharp_sampling_mixed {α c C : ℝ}
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hC : c < C) :
    ∃ K : ℝ, ∀ {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
      {G : SimpleGraph V} [DecidableRel G.Adj] {B : I → Finset V} {e : I → Sym2 V}
      {W : J → Finset V} {x : J → V},
      (∀ f : H.Copy G, (∃ i, B i ⊆ univ.image f ∧ ∃ u v, H.Adj u v ∧ e i = s(f u, f v)) ∨
        ∃ j, W j ⊆ univ.image f ∧ ∃ u v, H.Adj u v ∧ x j = f u ∧ f v ∉ W j) →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → K ≤ Fintype.card V * p →
        G.edgeFinset.card * p^2 ≤ C * (Fintype.card V * p)^α +
          ((∑ i, p^(B i).card) + ∑ j, (G.degree (x j) : ℝ) * p^((W j).card + 1)) := by
  obtain ⟨K, hK⟩ := sharp_ex_from_moment.{0} hα hc hf hC
  refine ⟨K, ?_⟩
  intro V I J _ _ _ _ G _ B e W x h p hp hp' hM
  refine (sampling_mixed h hp hp').trans (add_le_add ?_ le_rfl)
  have hn (S : Finset V) (_ : S ∈ univ.powerset) : 0 ≤ wt univ p S := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp'
    unfold wt
    positivity
  have hm := wt_second_moment (univ : Finset V) hp
  rw [card_univ] at hm
  have he := hK _ _ hn card _ hM hm
  rwa [wt_total, one_mul] at he

end
end Erdos713
