import Submission.FlowerEar

/-! # Connectivity and two-coloring of the ear graph -/

namespace Erdos571.Flower

open SimpleGraph Ear

variable {V : Type} (G : SimpleGraph V) (c : V → Bool) (ℓ : ℕ)

/-- Every position on an ear is reachable from its first endpoint. -/
lemma Ear.reachable_route (e : G.edgeSet) (i : Fin (ℓ + 2)) :
    (EarGraph G c ℓ).Reachable (base G (ends G c e).1) (route G c e i) := by
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ j ih => exact ih.trans (earGraph_adj_segment G c e j).reachable

private lemma reachable_base_of_adj {u v : V} (huv : G.Adj u v) :
    (EarGraph G c ℓ).Reachable (base G u) (base G v) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hpath := reachable_route G c ℓ e (Fin.last (ℓ + 1))
  rw [route_last] at hpath
  have he : s((ends G c e).1, (ends G c e).2) = s(u, v) := ends_spec G c e
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hpath
  · simpa only [h₁, h₂] using hpath.symm

/-- Subdividing a connected graph preserves reachability between its base vertices.
A single old edge witnesses both colors, so neither anchor is isolated. -/
theorem earGraph_connected (hG : G.Connected) (hE : G.edgeSet.Nonempty)
    (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) : (EarGraph G c ℓ).Connected := by
  have hbase (u v : V) : (EarGraph G c ℓ).Reachable (base G u) (base G v) := by
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (reachable_base_of_adj G c ℓ h).trans ih
  obtain ⟨e⟩ := hE.coe_sort
  obtain ⟨h₀, h₁⟩ := ends_colors G c hc e
  have hcolors : Function.Surjective c := by
    rintro (_ | _)
    · exact ⟨_, h₀⟩
    · exact ⟨_, h₁⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨base G (ends G c e).1, ?_⟩
  rintro (b | v | ⟨f, j⟩)
  · obtain ⟨v, rfl⟩ := hcolors b
    exact (hbase _ v).trans (earGraph_adj_spoke G c v).reachable
  · exact hbase _ v
  · apply (hbase _ (ends G c f).1).trans
    simpa only [route_inner] using reachable_route G c ℓ f j.castSucc.succ

/-- A base keeps its old color if the number of segments is odd, and is false
otherwise. Each anchor is the opposite of its bases, and the `j`-th interior
node has distance `j + 1` from the false end of its ear. -/
def Ear.color : EarVert G ℓ → Bool
  | .inl b => !(b && (ℓ + 1).bodd)
  | .inr (.inl v) => c v && (ℓ + 1).bodd
  | .inr (.inr (_, j)) => (j.val + 1).bodd

/-- Along the whole ear, including the two shared base vertices, the color is
exactly the parity of the position. -/
lemma Ear.color_route (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (e : G.edgeSet) (i : Fin (ℓ + 2)) : color G c ℓ (route G c e i) = i.val.bodd := by
  obtain ⟨h₀, h₁⟩ := ends_colors G c hc e
  cases i using Fin.cases with
  | zero => simp [color, base, h₀]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [color, base, h₁]
    | cast j => simp [color, node]

lemma Ear.color_ne_of_adj (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) {x y : EarVert G ℓ}
    (hxy : (EarGraph G c ℓ).Adj x y) : color G c ℓ x ≠ color G c ℓ y := by
  have hseg (e : G.edgeSet) (j : Fin (ℓ + 1)) :
      color G c ℓ (route G c e j.castSucc) ≠ color G c ℓ (route G c e j.succ) := by
    rw [color_route G c ℓ hc, color_route G c ℓ hc]
    change j.val.bodd ≠ j.val.succ.bodd
    rw [Nat.bodd_succ]
    exact Bool.self_ne_not _
  have hsp (v : V) : color G c ℓ (base G v) ≠ color G c ℓ (anchor G (c v)) :=
    Bool.self_ne_not _
  change s(x, y) ∈ _ ∧ _ at hxy
  rcases hxy.1 with ⟨⟨e, j⟩, h⟩ | ⟨v, h⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hseg e j
    · exact (hseg e j).symm
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsp v
    · exact (hsp v).symm

/-- The ear graph admits a proper Bool coloring, independently of connectivity. -/
theorem earGraph_exists_bool_coloring (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) :
    ∃ c' : EarVert G ℓ → Bool, ∀ ⦃x y⦄, (EarGraph G c ℓ).Adj x y → c' x ≠ c' y :=
  ⟨color G c ℓ, fun ⦃_ _⦄ h ↦ color_ne_of_adj G c ℓ hc h⟩

theorem earGraph_isBipartite (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) :
    (EarGraph G c ℓ).IsBipartite := by
  obtain ⟨c', hc'⟩ := earGraph_exists_bool_coloring G c ℓ hc
  simpa only [Fintype.card_bool] using
    (Coloring.mk (G := EarGraph G c ℓ) c' (fun h ↦ hc' h)).colorable

end Erdos571.Flower
