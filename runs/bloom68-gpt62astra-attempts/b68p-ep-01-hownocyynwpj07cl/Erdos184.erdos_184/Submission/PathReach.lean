import Submission.PathData

/-! The components of a shrinking partial matching of directed edges have
unique roots. Reachability from the roots partitions the unordered edge set. -/
namespace EG184.PathProof
noncomputable section
open Finset Relation
open scoped Classical

variable {E : Edges}
namespace Routing

def span (a : Dart) := gap a.1 a.2

lemma fall (R : Routing E) {a b : Dart} (h : R.step a b) : span b < span a := by
  unfold span; rw [R.follow h]; exact (R.inside h).decrease

def starts (R : Routing E) := R.D.filter (fun a => ¬∃ b, R.step b a)

def footprint (R : Routing E) (a : Dart) : Edges :=
  (R.D.filter (ReflTransGen R.step a)).image unordered

lemma mem_foot (R : Routing E) {a : Dart} {e : Edge} :
    e ∈ R.footprint a ↔ ∃ d ∈ R.D, ReflTransGen R.step a d ∧ unordered d = e := by
  constructor
  · intro h; obtain ⟨d,hd,he⟩ := mem_image.mp h
    exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2,he⟩
  · rintro ⟨d,hd,hr,he⟩; exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,hr⟩,he⟩

lemma foot_stop (R : Routing E) {a : Dart} (ha : a ∈ R.D) (hn : ¬∃ b, R.step a b) :
    R.footprint a = {unordered a} := by
  ext e; rw [R.mem_foot,mem_singleton]
  constructor
  · rintro ⟨d,_,hr,rfl⟩
    rcases hr.cases_head with rfl | ⟨_,h,_⟩
    · rfl
    · exact (hn ⟨_,h⟩).elim
  · rintro rfl; exact ⟨a,ha,.refl,rfl⟩

lemma foot_step (R : Routing E) {a b : Dart} (h : R.step a b) :
    R.footprint a = insert (unordered a) (R.footprint b) := by
  ext e; rw [R.mem_foot,mem_insert,R.mem_foot]
  constructor
  · rintro ⟨d,hd,hr,rfl⟩
    rcases hr.cases_head with rfl | ⟨c,hc,hcd⟩
    · exact Or.inl rfl
    · obtain rfl := R.next_unique h hc; exact Or.inr ⟨d,hd,hcd,rfl⟩
  · rintro (rfl | ⟨d,hd,hr,rfl⟩)
    · exact ⟨a,(R.step_mem h).1,.refl,rfl⟩
    · exact ⟨d,hd,hr.head h,rfl⟩

/-- Iterate backwards. The bounded quantity `span` strictly increases. -/
lemma root (R : Routing E) (a : Dart) (ha : a ∈ R.D) :
    ∃ s ∈ R.starts, ReflTransGen R.step s a := by
  by_cases h : ∃ b, R.step b a
  · obtain ⟨b,hb⟩ := h
    obtain ⟨s,hs,hr⟩ := R.root b (R.step_mem hb).1
    exact ⟨s,hs,hr.tail hb⟩
  · exact ⟨a,mem_filter.mpr ⟨ha,h⟩,.refl⟩
termination_by R.D.sup span - span a
decreasing_by
  have h₁ := R.fall hb
  have h₂ := Finset.le_sup (f := span) (R.step_mem hb).1
  omega

lemma root_unique (R : Routing E) {s t a : Dart} (hs : s ∈ R.starts) (ht : t ∈ R.starts)
    (hr : ReflTransGen R.step s a) (hr' : ReflTransGen R.step t a) : s = t := by
  induction hr with
  | refl =>
    rcases hr'.cases_tail with eq | ⟨_,_,h⟩
    · exact eq
    · exact ((mem_filter.mp hs).2 ⟨_,h⟩).elim
  | tail hr hb ih =>
    rcases hr'.cases_tail with eq | ⟨c,hr'',hc⟩
    · exact ((mem_filter.mp ht).2 ⟨_,eq ▸ hb⟩).elim
    · obtain rfl := R.prev_unique hb hc; exact ih hr''

lemma foot_disjoint (R : Routing E) {s t : Dart} (hs : s ∈ R.starts) (ht : t ∈ R.starts)
    (hne : s ≠ t) : Disjoint (R.footprint s) (R.footprint t) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨d,hd,hr,rfl⟩ := R.mem_foot.mp he
  obtain ⟨d',hd',hr',heq⟩ := R.mem_foot.mp he'
  obtain rfl := R.inj hd' hd heq
  exact hne (R.root_unique hs ht hr hr')

lemma foot_cover (R : Routing E) : R.starts.biUnion R.footprint = E := by
  refine Eq.trans ?_ R.cover; ext e; constructor
  · intro he; obtain ⟨s,_,hf⟩ := mem_biUnion.mp he
    obtain ⟨d,hd,_,he⟩ := R.mem_foot.mp hf; exact mem_image.mpr ⟨d,hd,he⟩
  · intro he; obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨s,hs,hr⟩ := R.root d hd
    exact mem_biUnion.mpr ⟨s,hs,R.mem_foot.mpr ⟨d,hd,hr,rfl⟩⟩

end Routing
end
end EG184.PathProof
