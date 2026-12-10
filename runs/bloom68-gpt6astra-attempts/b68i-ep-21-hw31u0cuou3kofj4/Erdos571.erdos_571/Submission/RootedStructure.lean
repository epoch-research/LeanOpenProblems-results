import Submission.RootedSubdivision

/-! # Structural invariants of rooted anchored subdivision

Old roots remain roots, path interiors are nonroots, and every retained anchor
has a nonroot neighbor. Positive-length subdivision therefore preserves all the
connected independent-root invariants, including connectedness of every positive
root power. -/

namespace RootedGraph

theorem tuple_reachable {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k + 1) → V) (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (j : Fin (k + 1)) : G.Reachable (p 0) (p j) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ i ih => exact ih.trans (hp i).reachable

namespace Frame
variable {V E : Type*} (F : Frame V E)

theorem independent_isIndepSet (hR : F.Independent) :
    F.graph.IsIndepSet {v | F.root v} := by
  rintro x hx y hy _ ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hR e ⟨hx, hy⟩
  · exact hR e ⟨hy, hx⟩

theorem a_pos [Finite V] (hF : F.Valid) : 0 < F.a :=
  Fintype.card_pos_iff.mpr hF.nonroot_nonempty

theorem b_pos [Fintype E] (hF : F.Valid) : 0 < F.b := by
  obtain ⟨r⟩ := hF.root_nonempty
  obtain ⟨v⟩ := hF.nonroot_nonempty
  have hne : r.val ≠ v.val := fun h => v.property (h ▸ r.property)
  obtain ⟨w, hw⟩ := (hF.connected.preconnected r.val v.val).nonempty_neighborSet_left hne
  obtain ⟨e, _⟩ := hw
  exact Fintype.card_pos_iff.mpr ⟨e⟩

theorem root_path_endpoint {k : ℕ} (e : E) (j : Fin (k + 1))
    (h : F.aRoot k (F.path k e j)) : j.val = 0 ∨ j.val = k := by
  unfold path at h
  split_ifs at h with h₀ h₁
  · exact Or.inl h₀
  · exact Or.inr h₁
  · exact h.elim

theorem raw_independent (hR : F.Independent) (k : ℕ) (p : F.AEdge k) :
    ¬ (F.aRoot k ((F.rawNet k).src p) ∧ F.aRoot k ((F.rawNet k).dst p)) := by
  rintro ⟨hs, hd⟩
  rcases p with ⟨e, i⟩ | v
  · change F.aRoot k (F.path k e i.castSucc) at hs
    change F.aRoot k (F.path k e i.succ) at hd
    have h₀ := F.root_path_endpoint e i.castSucc hs
    have h₁ := F.root_path_endpoint e i.succ hd
    have hi : i.val = 0 := by have := i.isLt; simp at h₀ h₁; omega
    have hk : i.val + 1 = k := by have := i.isLt; simp at h₀ h₁; omega
    have hk0 : k ≠ 0 := by omega
    apply hR e
    exact ⟨by simpa [path, hi, old, aRoot] using hs,
      by simpa [path, hk, hk0, old, aRoot] using hd⟩
  · exact v.property hd

theorem Ak_independent (hR : F.Independent) (k : ℕ) : (F.Ak k).Independent := by
  intro p h
  change (F.aRoot k ((F.rawNet k).orient (F.aColor k) |>.src p)) ∧
    (F.aRoot k ((F.rawNet k).orient (F.aColor k) |>.dst p)) at h
  dsimp only [EdgeGraph.orient] at h
  split_ifs at h
  · exact F.raw_independent hR k p h
  · exact F.raw_independent hR k p h.symm

theorem raw_path_adj (k : ℕ) (e : E) (i : Fin k) :
    (F.rawNet k).graph.Adj (F.path k e i.castSucc) (F.path k e i.succ) :=
  (F.rawNet k).edge_adj (.inl (e, i))

theorem raw_old_reachable {k : ℕ} (hk : 0 < k) {x y : V} (h : F.graph.Reachable x y) :
    (F.rawNet k).graph.Reachable (F.old k x) (F.old k y) := by
  apply reachable_lift (F.old k) ?_ h
  rintro u v ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h := tuple_reachable (F.rawNet k).graph (F.path k e) (F.raw_path_adj k e) (Fin.last k)
    simpa only [path_zero, path_last F hk] using h
  · have h := tuple_reachable (F.rawNet k).graph (F.path k e) (F.raw_path_adj k e) (Fin.last k)
    simpa only [path_zero, path_last F hk] using h.symm

theorem Ak_connected (hC : F.graph.Connected) {k : ℕ} (hk : 0 < k) : (F.Ak k).graph.Connected := by
  rw [Ak_graph]
  obtain ⟨r⟩ := hC.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨F.old k r, ?_⟩
  rintro (v | (⟨e, i⟩ | c))
  · exact F.raw_old_reachable hk (hC.preconnected r v)
  · have h := tuple_reachable (F.rawNet k).graph (F.path k e) (F.raw_path_adj k e)
      (AnchoredGraph.interiorIndex i)
    rw [path_zero, path_inside] at h
    exact (F.raw_old_reachable hk (hC.preconnected r (F.net.src e))).trans h
  · obtain ⟨v, hv⟩ := c.property
    have he : F.anchorOf v = c := Subtype.ext hv
    have h := (F.rawNet k).edge_adj (.inr v)
    change (F.rawNet k).graph.Adj (F.anchor k (F.anchorOf v)) (F.old k v.val) at h
    rw [he] at h
    exact (F.raw_old_reachable hk (hC.preconnected r v.val)).trans h.symm.reachable

theorem Ak_valid (hF : F.Valid) {k : ℕ} (hk : 0 < k) : (F.Ak k).Valid where
  independent := F.Ak_independent hF.independent k
  root_nonempty := by
    obtain ⟨r⟩ := hF.root_nonempty
    exact ⟨⟨F.old k r.val, r.property⟩⟩
  nonroot_nonempty := by
    obtain ⟨v⟩ := hF.nonroot_nonempty
    exact ⟨⟨F.old k v.val, v.property⟩⟩
  connected := F.Ak_connected hF.connected hk

theorem Ak_power_connected (hF : F.Valid) {k t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    ((F.Ak k).power (F.Ak_independent hF.independent k) t).graph.Connected :=
  (F.Ak k).power_connected _ (F.Ak_connected hF.connected hk) (F.Ak_valid hF hk).root_nonempty ht

end Frame
end RootedGraph
