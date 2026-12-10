import Submission.NearGeomIncidence
import Submission.NearGeomLoops
import Submission.NearGeomSignature

/-! Concrete one-orientation nonloop graphs. The orientation is chosen by the
keys (never by hidden natural digits), so it commutes with signature compression. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset
variable {A : Layout} {s t n n' : ℕ}

/-- A fixed strict total order suffices; mixed stages already have a specified direction. -/
def primary (s t : ℕ) (v : Key × Key) : Prop := s ≠ t ∨ WellOrderingRel v.1 v.2

def orient (A : Layout) (s t : ℕ) (X : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical exact X.filter fun z => primary s t (A.keyPair s t z)

lemma orient_noTwins (X : Finset (ℕ × ℕ)) (st : s=t) : NoTwins (A.orient s t X) := by
  classical
  subst t; intro z hz hr
  have e := (mem_filter.mp hz).2.resolve_left (not_not_intro rfl)
  have e' := (mem_filter.mp hr).2.resolve_left (not_not_intro rfl)
  exact ((asymm_of WellOrderingRel e) e').elim

lemma same_stage_cases {z : ℕ × ℕ} (hz : z ∈ A.edges s s n) :
    z ∈ A.loops s s n ∨ z ∈ A.orient s s (A.edges s s n) ∨ z.swap ∈ A.orient s s (A.edges s s n) := by
  classical
  rcases trichotomous_of WellOrderingRel (A.keyAt s z.1) (A.keyAt s z.2) with h|h|h
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hz,Or.inr h⟩))
  · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨swap_edges.mpr hz,Or.inr h⟩))

open Classical in
lemma keyPairs_orient (X : Finset (ℕ × ℕ)) : A.keyPairs s t (A.orient s t X) =
    (A.keyPairs s t X).filter (primary s t) := by
  simp only [keyPairs,orient,Multiset.filter_map,filter_val,Function.comp_def]

open Classical in
theorem orient_degree (h : A.Near s t) (hb : A.CellDegree 4) (v : Key) :
    (A.incidences s t (A.orient s t (A.edges s t n)) v).card ≤
      4^(min (A.hi s) (A.hi t)-max (A.lo s) (A.lo t)) :=
  incidences_degree h hb (filter_subset _ _) (orient_noTwins _) v

open Classical in
theorem orient_good_degree (h : A.Near s t) (v : Key) :
    (A.incidences s t (A.orient s t (A.goodEdges s t n)) v).card ≤ 1 :=
  good_incidences_degree h (filter_subset _ _) (orient_noTwins _) v

def ends (A : Layout) (s t : ℕ) (z : ℕ × ℕ) : Finset Key := by
  classical exact {A.keyAt s z.1, A.keyAt t z.2}

lemma mem_ends {z : ℕ × ℕ} {v : Key} : v ∈ A.ends s t z ↔ A.keyAt s z.1 = v ∨ A.keyAt t z.2 = v := by
  classical simp [ends,eq_comm]

theorem orient_good_matching (h : A.Near s t) :
    (A.orient s t (A.goodEdges s t n) : Set (ℕ × ℕ)).PairwiseDisjoint (A.ends s t) := by
  classical
  intro a ha b hb hne; apply Finset.disjoint_left.mpr; intro v hva hvb
  exact hne (card_le_one.mp (orient_good_degree (n:=n) h v) _ (mem_filter.mpr ⟨ha,mem_ends.mp hva⟩)
    _ (mem_filter.mpr ⟨hb,mem_ends.mp hvb⟩))
end Erdos66.Geom.Layout
