import Submission.EG.ProxyRequests

/-! Lift a single piece. In the active case append the whole routed path
after the cut body, so a length-zero link (a one-vertex word) works too. -/
namespace EG.Proxy
open Route

variable {B L Z : VSet} {F Q A E : Edges} {p : ℕ} {port : ℕ → ℕ}

theorem decode_spoke {x : ℕ} (hx : x ≠ p) : decode p port s(x,p) = s(x,port x) := by simp [hx]

/-- A singleton is decoded to its original singleton. A cycle not cut at
`p` has no edge to change. -/
theorem idle_atom (g : Geometry B L Z F Q p port) (sub : A ⊆ Q) (ha : Atom A)
    (idle : ¬ Nonempty (Visit p A)) : Atom (A.image (decode p port)) := by
  have spoke {x : ℕ} (hn : x ≠ p) (he : s(x,p) ∈ Q) : Atom (({s(x,p)} : Edges).image (decode p port)) := by
    obtain ⟨hx, hr, _⟩ := g.contact he
    rw [Finset.image_singleton, decode_spoke hn]
    exact .inl ⟨x, port x, fun h => Finset.disjoint_left.mp g.disj hx (h ▸ Finset.sdiff_subset hr), rfl⟩
  rcases ha with ⟨x, y, hne, rfl⟩ | ⟨l, hn, hl, rfl⟩
  · by_cases hy : y = p
    · subst y; exact spoke hne (sub (Finset.mem_singleton_self _))
    by_cases hx : x = p
    · subst x
      rw [Sym2.eq_swap (a := p) (b := y)] at sub ⊢
      exact spoke hne.symm (sub (Finset.mem_singleton_self _))
    rw [Finset.image_singleton, decode_mk, if_neg hx, if_neg hy]
    exact .inl ⟨x, y, hne, rfl⟩
  · rw [decode_ring port (fun hp => idle (cut hn hl hp))]
    exact .inr ⟨l, hn, hl, rfl⟩

/-- Every core vertex touched by the body of the cut is private. -/
theorem Visit.private_body (c : Visit p A) (g : Geometry B L Z F Q p port) (sub : A ⊆ Q)
    {v : ℕ} (hv : v ∈ c.body) (hb : v ∈ B) : v ∈ Z := by
  obtain ⟨e, he, hve⟩ := vertex_on_ring (List.mem_cons_of_mem p hv)
  exact g.private_vertex (sub ((congrArg (e ∈ ·) c.ring_eq).mpr he)) hve hb (fun h => c.miss (h ▸ hv))

/-- All path vertices, even the exempt endpoints, are regular. -/
theorem Visit.allowed_regular (c : Visit p A) (g : Geometry B L Z F Q p port) (sub : A ⊆ Q) (k : ℕ) :
    (c.req Z port k).allowed B ⊆ B \ Z := by
  intro v hv
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hv
  refine Finset.mem_sdiff.mpr ⟨hb, fun hz => hn (Finset.mem_sdiff.mpr ⟨hz, ?_⟩)⟩
  intro hend
  rcases (c.req_ends Z port k v).mp hend with rfl | rfl
  · exact (Finset.mem_sdiff.mp (g.contact (sub c.y_edge)).2.1).2 hz
  · exact (Finset.mem_sdiff.mp (g.contact (sub c.x_edge)).2.1).2 hz

/-- The two old spokes plus the path line (and precisely these) replace the
two proxy spokes. The returned atom is one vertex-simple cyclic word. -/
theorem Visit.lift_atom (c : Visit p A) (g : Geometry B L Z F Q p port) (sub : A ⊆ Q) {k : ℕ} {l : List ℕ}
    (path : Path E ((c.req Z port k).allowed B) (port c.y) (port c.x) l) :
    Atom (A.image (decode p port) ∪ pathEdges l) := by
  have hx : c.x ≠ p := fun h => c.miss ((congrArg (· ∈ c.body) h).mp c.x_mem)
  have hy : c.y ≠ p := fun h => c.miss ((congrArg (· ∈ c.body) h).mp c.y_mem)
  refine .inr ⟨c.body ++ l, List.nodup_append.mpr ⟨c.simple, path.simple, ?_⟩, ?_, ?_⟩
  · rintro v hv _ hw rfl
    have hr := Finset.mem_sdiff.mp (c.allowed_regular g sub k (path.vertices (List.mem_toFinset.mpr hw)))
    exact hr.2 (c.private_body g sub hv hr.1)
  · rw [List.length_append]
    have := List.length_pos_iff.mpr path.nonempty
    have := c.long
    omega
  · calc
      _ = (pathEdges c.body ∪ {s(c.x,p),s(c.y,p)}).image (decode p port) ∪ pathEdges l :=
        congrArg (fun S : Edges => S.image (decode p port) ∪ pathEdges l) c.spokes
      _ = _ := by
        rw [ring_seams c.first c.last path.first path.last, Finset.image_union, decode_line port c.miss,
          Finset.image_insert, Finset.image_singleton, decode_spoke hx, decode_spoke hy,
          Sym2.eq_swap (a := port c.x) (b := c.x)]
        ext e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto

end EG.Proxy
