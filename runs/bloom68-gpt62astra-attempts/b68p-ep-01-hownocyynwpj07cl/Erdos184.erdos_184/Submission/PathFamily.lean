import Submission.PathWords

/-! Take one forward word per root. For the terminal count, assign to each path
ending at `x` a terminal neighbor `w`. The edge `{x,w}` identifies the path
uniquely, by edge disjointness. -/
namespace EG184.PathProof.Routing
noncomputable section
open Finset
open scoped Classical

variable {E : Edges} {V : Finset ℕ}

structure Family (R : Routing E) (V : Finset ℕ) where
  paths : Finset (List ℕ)
  word : ∀ p ∈ paths, ∃ a ∈ R.starts, R.Word V a p
  cover : paths.biUnion pathEdges = E
  disj : (paths : Set (List ℕ)).PairwiseDisjoint pathEdges

lemma family (R : Routing E) (hOn : On E V) : Nonempty (Family R V) := by
  choose! f hf using R.word hOn
  have hw (a : Dart) (ha : a ∈ R.starts) := hf a (mem_filter.mp ha).1
  let P := R.starts.image f
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro p hp; obtain ⟨a,ha,rfl⟩ := mem_image.mp hp; exact ⟨a,ha,hw a ha⟩
  · refine Eq.trans ?_ R.foot_cover; ext e; constructor
    · intro he; obtain ⟨p,hp,he⟩ := mem_biUnion.mp he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact mem_biUnion.mpr ⟨a,ha,(hw a ha).edges ▸ he⟩
    · intro he; obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨f a,mem_image_of_mem f ha,(hw a ha).edges ▸ he⟩
  · intro p hp q hq hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    change Disjoint (pathEdges (f a)) (pathEdges (f b))
    rw [(hw a ha).edges,(hw b hb).edges]
    exact R.foot_disjoint ha hb (fun h => hne (congrArg f h))

variable {R : Routing E}

lemma Family.end_witness (F : Family R V) (x : ℕ) {p : List ℕ} (hp : p ∈ F.paths)
    (hend : p.head? = some x ∨ p.getLast? = some x) : ∃ w ∈ R.pins x, s(x,w) ∈ pathEdges p := by
  obtain ⟨a,ha,h⟩ := F.word _ hp
  rcases hend with hhead|hlast
  · obtain ⟨l,hl⟩ := h.first
    have eq : a.1 = x := by simpa only [hl,List.head?_cons,Option.some.injEq] using hhead
    subst x
    exact ⟨a.2,R.start_pin a (mem_filter.mp ha).1 (mem_filter.mp ha).2,hl ▸ mem_insert_self ..⟩
  · exact h.last x hlast

lemma Family.ends (F : Family R V) (x : ℕ) :
    (F.paths.filter (fun p => p.head? = some x ∨ p.getLast? = some x)).card ≤ 6 := by
  let T := F.paths.filter (fun p => p.head? = some x ∨ p.getLast? = some x)
  have H (p : List ℕ) (hp : p ∈ T) := F.end_witness x (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! g hm he using H
  refine (card_le_card_of_injOn (s := T) (t := R.pins x) g (fun p hp => hm p hp) ?_).trans (R.pin_count x)
  intro p hp q hq heq
  apply F.disj.elim (mem_filter.mp hp).1 (mem_filter.mp hq).1
  intro hd; have h₁ := he p hp; rw [heq] at h₁
  exact disjoint_left.mp hd h₁ (he q hq)

lemma Family.card (F : Family R V) : F.paths.card ≤ 6 * V.card := by
  let T (x : ℕ) := F.paths.filter (fun p => p.head? = some x ∨ p.getLast? = some x)
  have hsub : F.paths ⊆ V.biUnion T := by
    intro p hp; obtain ⟨a,_,h⟩ := F.word p hp; obtain ⟨l,hl⟩ := h.first
    have hm : a.1 ∈ p := by rw [hl]; exact List.mem_cons_self
    exact mem_biUnion.mpr ⟨a.1,h.support _ hm,mem_filter.mpr ⟨hp,Or.inl (by rw [hl]; rfl)⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ V, 6 := Finset.sum_le_sum fun x _ => F.ends x
    _ = _ := by simp [Nat.mul_comm]

end
end EG184.PathProof.Routing
