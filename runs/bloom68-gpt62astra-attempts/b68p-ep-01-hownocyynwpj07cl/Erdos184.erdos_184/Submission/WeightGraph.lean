import Submission.Interfaces

/-! Elementary edge and vertex deletions for the weighted induction. -/
namespace EG184.Weight
open Finset

lemma nb_mono {F E : Edges} (h : F ⊆ E) (v : ℕ) : nb F v ⊆ nb E v :=
  fun _ hw => mem_nb.mpr (h (mem_nb.mp hw))

lemma deg_mono {F E : Edges} (h : F ⊆ E) (v : ℕ) : deg F v ≤ deg E v :=
  card_le_card (nb_mono h v)

/-- In a word with one extra closing vertex, every original occurrence has an
outgoing edge. In particular this includes the *last* vertex of the word. -/
private lemma path_incident (z : ℕ) {v : ℕ} (l : List ℕ) (hv : v ∈ l) :
    ∃ w, s(v,w) ∈ pathEdges (l ++ [z]) := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨z, mem_insert_self ..⟩
    | cons y t =>
      rcases List.mem_cons.mp hv with rfl | ht
      · exact ⟨y, mem_insert_self ..⟩
      · obtain ⟨w,hw⟩ := ih ht
        exact ⟨w, mem_insert_of_mem hw⟩

lemma cycle_incident {l : List ℕ} {v : ℕ} (hv : v ∈ l.toFinset) :
    ∃ w, s(v,w) ∈ cycleEdges l := by
  cases l with
  | nil => simp at hv
  | cons x t => exact path_incident x (x :: t) (List.mem_toFinset.mp hv)

lemma cycle_deg_lt {l : List ℕ} {E : Edges} (hE : cycleEdges l ⊆ E) {v : ℕ}
    (hv : v ∈ l.toFinset) : deg (E \ cycleEdges l) v < deg E v := by
  obtain ⟨w,hw⟩ := cycle_incident hv
  apply card_lt_card ((ssubset_iff_of_subset (nb_mono sdiff_subset v)).mpr ?_)
  exact ⟨w,mem_nb.mpr (hE hw),fun h => (mem_sdiff.mp (mem_nb.mp h)).2 hw⟩

/-- Removing a set of edges exhausting `I` allows all of `I` to be deleted. -/
lemma residual_on {E D : Edges} {V I : Finset ℕ} (hOn : On E V)
    (hexh : ∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) : On (E \ D) (V \ I) := by
  intro x y he
  obtain ⟨hE,hn⟩ := mem_sdiff.mp he
  obtain ⟨hx,hy,hne⟩ := hOn x y hE
  refine ⟨mem_sdiff.mpr ⟨hx,fun h => hn (hexh x h y hE)⟩,mem_sdiff.mpr ⟨hy,?_⟩,hne⟩
  intro h
  rw [Sym2.eq_swap] at hE hn
  exact hn (hexh y h x hE)

lemma reassemble {E D : Edges} (hD : D ⊆ E) {a b : ℕ} (h₁ : Sol D a) (h₂ : Sol (E \ D) b) :
    Sol E (a+b) := union_sdiff_of_subset hD ▸ Sol.join disjoint_sdiff h₁ h₂

private lemma singles (D : Edges) (hloop : ∀ v : ℕ, s(v,v) ∉ D) : Sol D D.card := by
  induction D using Finset.induction_on with
  | empty => simpa using Sol.empty
  | insert e D he ih =>
    obtain ⟨x,y⟩ := e
    have hn : x ≠ y := fun h => hloop y (h ▸ mem_insert_self ..)
    have hD := ih (fun v hv => hloop v (mem_insert_of_mem hv))
    rw [card_insert_of_notMem he, Nat.add_comm, ← singleton_union]
    exact Sol.join (disjoint_singleton_left.mpr he) (Sol.edge x y hn) hD

/-- A star can be exhausted by at most one single edge per neighbor. -/
lemma star {E : Edges} {V : Finset ℕ} (hOn : On E V) (v : ℕ) :
    ∃ D ⊆ E, (∀ y, s(v,y) ∈ E → s(v,y) ∈ D) ∧ Sol D (deg E v) := by
  let D := (nb E v).image (fun w => s(v,w))
  have hD : D ⊆ E := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact mem_nb.mp hw
  refine ⟨D,hD,fun y hy => mem_image.mpr ⟨y,mem_nb.mpr hy,rfl⟩,?_⟩
  exact Sol.mono card_image_le (singles D (fun w hw => (hOn w w (hD hw)).2.2 rfl))

end EG184.Weight
