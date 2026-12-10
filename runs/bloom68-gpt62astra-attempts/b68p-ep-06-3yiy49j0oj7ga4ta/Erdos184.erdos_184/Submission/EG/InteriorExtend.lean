import Submission.EG.InteriorPad
import Submission.EG.InteriorTickets

/-! # Extend one positive main path to terminals in `U`

A terminal in `U` stays where it is. A hub terminal uses a private candidate
of the omitted colour. At the second end we exclude the first terminal, so
even two hubs with overlapping neighbour sets yield a simple extended path.
-/
namespace EG.Interior

def single (i : Fin 3) (q : List ℕ) : Batch := ⟨[q],i⟩

@[simp] theorem single_edges (i : Fin 3) (q : List ℕ) : (single i q).edges = pathEdges q := by
  simp [single,Batch.edges]

@[simp] theorem single_load (i : Fin 3) (q : List ℕ) (x : ℕ) :
    (single i q).load x = if first q = x ∨ last q = x then 1 else 0 := by
  by_cases h : first q = x ∨ last q = x <;> simp [Batch.load,single,h]

private structure Choice (U H : Finset ℕ) (t : ℕ → Finset ℕ) (z : ℕ) (o : Option ℕ) : Prop where
  terminal : o.getD z ∈ U
  spent : ∀ x, o = some x → z ∈ H ∧ x ∈ t z

private theorem choose_end {U H : Finset ℕ} {t : ℕ → Finset ℕ} {z : ℕ} (hz : z ∈ U ∪ H)
    (hs : z ∈ H → 2 ≤ (t z).card) (ht : z ∈ H → t z ⊆ U) (avoid : ℕ) :
    ∃ o, Choice U H t z o ∧ ∀ x, o = some x → x ≠ avoid := by
  by_cases hu : z ∈ U
  · exact ⟨none, ⟨hu,by simp⟩,by simp⟩
  · have hh := (Finset.mem_union.mp hz).resolve_left hu
    obtain ⟨x,hx,hn⟩ := Finset.exists_mem_ne (hs hh) avoid
    exact ⟨some x,⟨ht hh hx,by simpa using And.intro hh hx⟩,by simpa using hn⟩

private theorem Choice.edge_sub {U H : Finset ℕ} {t : ℕ → Finset ℕ} {z : ℕ} {o : Option ℕ}
    (h : Choice U H t z o) : padEdge z o ⊆ spokeEdges H t := by
  intro e he
  obtain ⟨x,ho,rfl⟩ := mem_padEdge.mp he
  obtain ⟨hz,hx⟩ := h.spent x ho
  exact mem_spokeEdges.mpr ⟨z,hz,x,hx,rfl⟩

private theorem Choice.charge {U H : Finset ℕ} {t : ℕ → Finset ℕ} {z x : ℕ} {o : Option ℕ}
    (h : Choice U H t z o) {p : List ℕ} (hz : Hits p z) (hx : o.getD z = x) :
    Hits p x ∨ ∃ w ∈ H, Hits p w ∧ x ∈ t w := by
  subst x
  cases o with
  | none => exact Or.inl hz
  | some x => exact Or.inr ⟨z,(h.spent x rfl).1,hz,(h.spent x rfl).2⟩

/-- Certificates carried by the one-path batch. In the upper edge bound the
only possible non-main edges come from the candidate pairs for this path. -/
structure Extension (U H : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3) (t : ℕ → Finset ℕ)
    (p q : List ℕ) : Prop where
  valid : (single i q).valid U col
  keep : pathEdges p ⊆ pathEdges q
  sub : pathEdges q ⊆ pathEdges p ∪ spokeEdges H t
  charge : ∀ x, first q = x ∨ last q = x → Hits p x ∨ ∃ z ∈ H, Hits p z ∧ x ∈ t z

theorem extend_one {U H : Finset ℕ} {col : ℕ → Fin 3} {i : Fin 3} {p : List ℕ} {t : ℕ → Finset ℕ}
    (hp : p.Nodup) (hlen : 2 ≤ p.length) (hv : p.toFinset ⊆ verts U H col i)
    (supply : ∀ z ∈ H, Hits p z → 2 ≤ (t z).card) (row : ∀ z ∈ H, ∀ x ∈ t z, x ∈ U ∧ col x = i) :
    ∃ q, Extension U H col i t p q := by
  have hne : p ≠ [] := by intro he; simp [he] at hlen
  have hs {x} (hx : x ∈ p) : x ∈ U ∪ H ∧ col x ≠ i := Finset.mem_filter.mp (hv (List.mem_toFinset.mpr hx))
  have hf := first_spec hne
  have hl := last_spec hne
  have pick {z} (hm : z ∈ p) (hh : Hits p z) (avoid : ℕ) := choose_end (hs hm).1
    (fun hz => supply z hz hh) (fun hz x hx => (row z hz x hx).1) avoid
  obtain ⟨a,ha,_⟩ := pick (List.mem_of_head? hf) (Or.inl hf) 0
  obtain ⟨b,hb,hab⟩ := pick (List.mem_of_getLast? hl) (Or.inr hl) (a.getD (first p))
  let q := padded a p b
  have hfirst : first q = a.getD (first p) := padded_first a b hne
  have hlast : last q = b.getD (last p) := padded_last a b hne
  have fresh {z o} (h : Choice U H t z o) (x : ℕ) (hx : o = some x) : x ∉ p :=
    fun hm => (hs hm).2 ((row z (h.spent x hx).1 x (h.spent x hx).2).2)
  have hn : q.Nodup := padded_nodup hp (fresh ha) (fresh hb) fun x hax hbx =>
    hab x hbx (by simp [hax])
  have hlen' : 2 ≤ q.length := by simp only [q, padded, List.length_append]; omega
  refine ⟨q, ⟨⟨by simp [single], ?_, by simp [single], ?_⟩, ?_, ?_, ?_⟩⟩
  · intro l hm; obtain rfl : l = q := List.mem_singleton.mp hm
    exact ⟨hn,hlen',hfirst ▸ ha.terminal,hlast ▸ hb.terminal⟩
  · intro l hm x hx _ hci; obtain rfl : l = q := List.mem_singleton.mp hm
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (by rw [hfirst,Option.mem_toList.mp hx]; rfl)
      · exact ((hs hx).2 hci).elim
    · exact Or.inr (by rw [hlast,Option.mem_toList.mp hx]; rfl)
  · rw [show pathEdges q = _ from padded_edges a b hne]
    exact (Finset.subset_union_left).trans Finset.subset_union_left
  · rw [show pathEdges q = _ from padded_edges a b hne]
    exact Finset.union_subset (Finset.union_subset Finset.subset_union_left (ha.edge_sub.trans Finset.subset_union_right))
      (hb.edge_sub.trans Finset.subset_union_right)
  · intro x hx; rw [hfirst,hlast] at hx
    exact hx.elim (ha.charge (Or.inl hf)) (hb.charge (Or.inr hl))

end EG.Interior
