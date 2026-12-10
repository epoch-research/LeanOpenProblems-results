import Submission.LightSelection

/-! # The branch graph of a packing

Use the two images of the branch positions, tagged with their roles. Projection
forgets the tag injectively: the labels on these two images are distinct.
-/

namespace E571.Light

private theorem branchIdx_inj (s : ℕ) : Function.Injective (branchIdx s) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [branchIdx]

namespace Packing
variable {V : Type} {G : SimpleGraph V} {s : ℕ} (P : Packing G s)

noncomputable def bank (b : Bool) : Finset V :=
  open Classical in P.family.image fun p => p (branchIdx s b)

abbrev W := (b : Bool) × ↥(P.bank b)

def vertex (x : P.W) : V := x.2.val

def color (x : P.W) : Bool := x.1

theorem label_vertex (x : P.W) : P.label (P.vertex x) = branchIdx s (P.color x) := by
  classical
  rcases x with ⟨b,x,hx⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact P.labeled p hp _

theorem vertex_inj : Function.Injective P.vertex := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have ha := P.label_vertex ⟨a,x⟩
  have hb := P.label_vertex ⟨b,y⟩
  rw [he] at ha
  have hab : a = b := branchIdx_inj _ (ha.symm.trans hb)
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext he)

theorem pin_adj_vertex (x : P.W) : G.Adj (P.pin (P.color x)) (P.vertex x) := by
  classical
  rcases x with ⟨b,x,hx⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  change G.Adj (P.pin b) (p (branchIdx s b))
  rw [← P.pinned p hp b]
  cases b
  · exact (P.isPath p hp).2 ⟨0, by omega⟩
  · exact ((P.isPath p hp).2 ⟨s+2, by omega⟩).symm

/-- There are at most two pin neighborhoods' worth of branch vertices. -/
theorem vertex_count [Fintype V] [DecidableRel G.Adj] {K d : ℕ}
    (hdeg : ∀ x, G.degree x ≤ K*d) : Fintype.card P.W ≤ 2*K*d := by
  classical
  have h (b : Bool) : (P.bank b).card ≤ K*d := by
    have hsub : P.bank b ⊆ G.neighborFinset (P.pin b) := by
      intro x hx
      exact (G.mem_neighborFinset _ _).mpr (P.pin_adj_vertex ⟨b, x, hx⟩)
    exact (Finset.card_le_card hsub).trans (hdeg _)
  simp only [W, Fintype.card_sigma, Fintype.sum_bool, Fintype.card_coe]
  rw [Nat.mul_assoc]
  have := h true
  have := h false
  omega

open Classical in
def endpoint (p : ↥P.family) (b : Bool) : P.W :=
  ⟨b, p.val (branchIdx s b), Finset.mem_image_of_mem _ p.property⟩

def dir (x y : P.W) := ∃ p : ↥P.family, x = P.endpoint p false ∧ y = P.endpoint p true

def graph : SimpleGraph P.W := SimpleGraph.fromRel P.dir

theorem graph_proper : Proper P.graph P.color := by
  intro x y h
  rcases ((SimpleGraph.fromRel_adj P.dir x y).mp h).2 with ⟨p,rfl,rfl⟩ | ⟨p,rfl,rfl⟩ <;> exact Bool.noConfusion

/-- Each retained ordered pair gives a distinct unordered edge. -/
theorem edge_count [DecidableRel P.graph.Adj] : P.family.card ≤ P.graph.edgeFinset.card := by
  classical
  let edge (p : ↥P.family) : P.graph.edgeSet :=
    ⟨s(P.endpoint p false, P.endpoint p true), P.graph.mem_edgeSet.mpr ((SimpleGraph.fromRel_adj ..).mpr
      ⟨fun h => Bool.false_ne_true (congrArg P.color h), Or.inl ⟨p, rfl, rfl⟩⟩)⟩
  have hinj : Function.Injective edge := by
    intro p q h
    have he : s(P.endpoint p false, P.endpoint p true) = s(P.endpoint q false, P.endpoint q true) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,_⟩
    · exact Subtype.ext (P.pair_inj p.val p.property q.val q.property (congrArg P.vertex hl) (congrArg P.vertex hr))
    · exact (Bool.false_ne_true (congrArg P.color hl)).elim
  simpa only [Fintype.card_coe, SimpleGraph.card_edgeSet] using Fintype.card_le_of_injective edge hinj

end Packing
end E571.Light
