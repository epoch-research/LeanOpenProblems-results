import Submission.LocalDefs
import Submission.BatchesLayout

/-!
# Batching the edges at bounded-degree targets

`Weighted184.exists_fanPacking_of_sum_le` gives the batching theorem using the
explicit sum of part sizes. `Weighted184.exists_fanPacking` infers that bound
from disjointness. All divisions in the quantitative bound are natural-number
divisions, and the constant is 12 (no additive error).
-/

open SimpleGraph
open scoped Classical
namespace Weighted184
universe u
variable {V : Type u} [Fintype V]

namespace Batches
variable {F : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}
  {P : Finset (Fan V)} {R : Finset (Sym2 V)} {label : V → Finset V} {key : Fan V → Bin V}
  {bins : Finset (Bin V)} {D h : ℕ} {A : Scheme V} {raw : A.Idx → Fan V}

private theorem finish (H : Stock F T parts P R label) (C : Colored P label key bins h)
    (L : Layout P key bins h A raw) (hD : ∀ v ∈ T, F.degree v ≤ D) :
    ∃ E, FanPacking F T parts A E D ∧ Fintype.card A.Idx ≤ F.edgeFinset.card ∧
      E.card + A.n ≤ Fintype.card V + 3 * bins.card := by
  classical
  let U := lost P raw
  let E := R ∪ U.biUnion Fan.edges
  have adj (i) := orient_adj i.2.val (H.adj (raw i) (L.mem i))
  have hadj (i) : F.Adj (A.body i).a (A.body i).m ∧ F.Adj (A.body i).m (A.body i).b ∧
      (A.body i).a ≠ (A.body i).b := by rw [L.body]; exact adj i
  have edges (i) : (A.body i).edges = (raw i).edges := by rw [L.body,orient_edges]
  have fresh (i j) (hne : i ≠ j) : Disjoint (A.body i).edges (A.body j).edges := by
    rw [edges,edges]; exact H.fresh _ (L.mem i) _ (L.mem j) (fun e => hne (L.inj e))
  refine ⟨E,?_,?_,?_⟩
  · constructor
    · exact hadj
    · intro i j hbatch hne
      simp only [L.body,orient_verts]
      exact C.sep _ (L.mem i) _ (L.mem j) (fun e => hne (L.inj e)) (L.batch i j hbatch)
    · exact fresh
    · intro e he
      rcases Finset.mem_union.mp he with hr | hu
      · exact H.singles hr
      · obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp hu
        have ha := H.adj _ (Finset.mem_filter.mp hf).1
        rcases Finset.mem_insert.mp he with rfl | hb
        · exact F.mem_edgeFinset.mpr ha.1
        · obtain rfl := Finset.mem_singleton.mp hb
          exact F.mem_edgeFinset.mpr ha.2.1
    · intro i
      rw [edges,Finset.disjoint_union_left,Finset.disjoint_biUnion_left]
      refine ⟨H.avoid _ (L.mem i),?_⟩
      intro f hf
      obtain ⟨hf,hnot⟩ := Finset.mem_filter.mp hf
      exact H.fresh _ hf _ (L.mem i) (fun e => hnot ⟨i,e.symm⟩)
    · intro x hx y hxy
      rcases H.cover x hx y hxy with hr | ⟨f,hf,he⟩
      · exact Or.inl (Finset.mem_union_left _ hr)
      · by_cases seen : ∃ i, raw i = f
        · obtain ⟨i,rfl⟩ := seen
          exact Or.inr ⟨i,by rwa [edges]⟩
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨f,Finset.mem_filter.mpr ⟨hf,seen⟩,he⟩))
    · exact layout_joins C L fun f hf => ⟨H.labels _ (H.ends f hf).1,H.labels _ (H.ends f hf).2⟩
    · intro v
      have term := terminalBound Finset.univ A.body (fun i _ => ⟨(hadj i).1,(hadj i).2.1⟩)
        (fun i _ => by rw [L.body]; exact orient_ends _ (H.ends _ (L.mem i)))
        (fun i _ j _ => fresh i j) hD v
      have dis : Disjoint (Finset.univ.filter fun i => (A.body i).a = v)
          (Finset.univ.filter fun i => (A.body i).b = v) := by
        apply Finset.disjoint_left.mpr
        intro i ha hb
        exact (hadj i).2.2 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      rw [Finset.filter_or,Finset.card_union_of_disjoint dis] at term
      have shift : (Finset.univ.filter (fun i => (A.body (A.nxt i)).a = v)).card ≤
          (Finset.univ.filter fun i => (A.body i).a = v).card :=
        Finset.card_le_card_of_injOn A.nxt (fun i hi => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩) (nxt_injective A).injOn
      omega
  · refine le_trans ?_ (stock_card H)
    simpa only [Finset.card_univ] using Finset.card_le_card_of_injOn raw (s := Finset.univ)
      (t := P) (fun i _ => L.mem i) L.inj.injOn
  · have hu : (U.biUnion Fan.edges).card ≤ U.card * 2 := by
      calc
        _ ≤ ∑ f ∈ U, f.edges.card := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ U, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = _ := by simp
    have he : E.card ≤ R.card + (U.biUnion Fan.edges).card := Finset.card_union_le ..
    have hl : U.card ≤ bins.card := L.trim
    have := L.count
    have := H.few
    omega

end Batches

/-- A fan packing with bounded batch length, at most one request per edge, and
linear cost in `b + q²(D+1) + m/h`. Choosing a single label for each target
means that only the sum bound on the parts is needed, not disjointness. -/
theorem exists_fanPacking_of_sum_le (F : SimpleGraph V) (T : Finset V) (parts : Finset (Finset V))
    {D h : ℕ} (hD : ∀ x ∈ T, F.degree x ≤ D) (hc : ∀ x ∈ T, ∃ C ∈ parts, x ∈ C)
    (hs : ∑ C ∈ parts, C.card ≤ Fintype.card V) (hh : 1 ≤ h) :
    ∃ (A : Scheme V) (E : Finset (Sym2 V)), FanPacking F T parts A E D ∧
      (∀ j, A.len j ≤ h) ∧ Fintype.card A.Idx ≤ F.edgeFinset.card ∧
      E.card + A.n ≤ 12 * (Fintype.card V + parts.card^2 * (D+1) + F.edgeFinset.card / h) := by
  obtain ⟨P,R,label,H⟩ := Batches.stock F T parts hc
  obtain ⟨key,bins,C,hcount⟩ := Batches.palette H hD hh hs
  obtain ⟨A,raw,L⟩ := Batches.layout C
  obtain ⟨E,packing,hidx,hcost⟩ := Batches.finish H C L hD
  refine ⟨A,E,packing,L.short,hidx,?_⟩
  rw [show 4 * parts.card^2 * (D+1) = 4 * (parts.card^2 * (D+1)) by ring] at hcount
  generalize F.edgeFinset.card / h = n at hcount ⊢
  omega

/-- Disjoint-parts version of `exists_fanPacking_of_sum_le`. The parts need
cover only the targets, not all vertices. -/
theorem exists_fanPacking (F : SimpleGraph V) (T : Finset V) (parts : Finset (Finset V))
    {D h : ℕ} (hD : ∀ x ∈ T, F.degree x ≤ D)
    (hd : (parts : Set (Finset V)).PairwiseDisjoint id) (hc : ∀ x ∈ T, ∃ C ∈ parts, x ∈ C)
    (hh : 1 ≤ h) :
    ∃ (A : Scheme V) (E : Finset (Sym2 V)), FanPacking F T parts A E D ∧
      (∀ j, A.len j ≤ h) ∧ Fintype.card A.Idx ≤ F.edgeFinset.card ∧
      E.card + A.n ≤ 12 * (Fintype.card V + parts.card^2 * (D+1) + F.edgeFinset.card / h) := by
  apply exists_fanPacking_of_sum_le F T parts hD hc _ hh
  simpa only [Finset.card_biUnion hd, id_eq] using (parts.biUnion id).card_le_univ

end Weighted184
