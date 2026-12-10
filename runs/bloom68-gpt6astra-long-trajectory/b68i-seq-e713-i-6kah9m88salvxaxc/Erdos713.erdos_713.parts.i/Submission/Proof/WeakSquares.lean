import Submission.Proof.WeakPhysical
import Submission.Proof.WeakProbability

/-! Actual unordered squares; the generic eight-orientation geometry is
adapted from R111 RungSquare, without its ladder or source dependencies. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace WeakSector
attribute [local instance 2000] graphDecidable
attribute [local instance] Classical.propDecidable
open Finset SimpleGraph
universe u
variable {V : Type u}

abbrev Rung (V : Type u) := V × V
abbrev SquareKey (V : Type u) := Sym2 (Sym2 V)

def squareKey (r s : Rung V) : SquareKey V := s(s(r.1, s.2), s(r.2, s.1))

/-- The six inequalities and four actual edges of x--y--v--u--x. -/
def IsSquare (G : SimpleGraph V) (r s : Rung V) : Prop :=
  r.1 ≠ r.2 ∧ r.1 ≠ s.1 ∧ r.1 ≠ s.2 ∧ r.2 ≠ s.1 ∧ r.2 ≠ s.2 ∧ s.1 ≠ s.2 ∧
  G.Adj r.1 r.2 ∧ G.Adj s.1 s.2 ∧ G.Adj r.1 s.1 ∧ G.Adj r.2 s.2

namespace IsSquare
variable {G : SimpleGraph V} {r s : Rung V}
theorem symm (h : IsSquare G r s) : IsSquare G s r := by
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  simp only [IsSquare] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h6,h2.symm,h4.symm,h3.symm,h5.symm,h1,e2,e1,e3.symm,e4.symm⟩
theorem swap (h : IsSquare G r s) : IsSquare G r.swap s.swap := by
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  simp only [IsSquare, Prod.swap] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h1.symm,h5,h4,h3,h2,h6.symm,e1.symm,e2.symm,e4,e3⟩
theorem transpose (h : IsSquare G r s) : IsSquare G (r.1,s.1) (r.2,s.2) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h2,h1,h3,h4.symm,h6,h5,e3,e4,e1,e2⟩
end IsSquare

@[simp] theorem squareKey_symm (r s : Rung V) : squareKey s r = squareKey r s := by
  simp only [squareKey, Sym2.eq_iff]; tauto
@[simp] theorem squareKey_swap (r s : Rung V) : squareKey r.swap s.swap = squareKey r s := by
  exact Sym2.eq_swap
@[simp] theorem squareKey_transpose (r s : Rung V) :
    squareKey (r.1,s.1) (r.2,s.2) = squareKey r s := by
  simp only [squareKey, Sym2.eq_iff]; tauto

noncomputable def orientations [Fintype V] (G : SimpleGraph V) : Finset (Rung V × Rung V) :=
  {p | IsSquare G p.1 p.2}
noncomputable def squares [Fintype V] (G : SimpleGraph V) : Finset (SquareKey V) :=
  (orientations G).image (fun p => squareKey p.1 p.2)

/-- The eight and only eight orientations of an actual square. -/
noncomputable def orbit (r s : Rung V) : Finset (Rung V × Rung V) := by
  classical
  exact {(r,s), (r.swap,s.swap), (s,r), (s.swap,r.swap),
    ((r.1,s.1),(r.2,s.2)), ((s.1,r.1),(s.2,r.2)),
    ((r.2,s.2),(r.1,s.1)), ((s.2,r.2),(s.1,r.1))}

theorem key_eq_iff_mem_orbit (r s a b : Rung V) :
    squareKey a b = squareKey r s ↔ (a,b) ∈ orbit r s := by
  classical
  rcases r with ⟨r₀,r₁⟩; rcases s with ⟨s₀,s₁⟩
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩
  constructor
  · intro h
    simp only [squareKey, Sym2.eq_iff] at h
    rcases h with (⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ |
      ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩) <;> simp [orbit, Prod.swap]
  · intro h
    simp only [orbit, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h <;>
      cases h <;> simp [squareKey]

theorem orbit_isSquare {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s)
    {p : Rung V × Rung V} (hp : p ∈ orbit r s) : IsSquare G p.1 p.2 := by
  classical
  simp only [orbit, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact h.swap
  · exact h.symm
  · exact h.swap.symm
  · exact h.transpose
  · exact h.transpose.swap
  · exact h.transpose.symm
  · exact h.transpose.swap.symm

theorem orbit_card {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s) :
    (orbit r s).card = 8 := by
  classical
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simp [orbit, Prod.swap, h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem fiber_eq_orbit [Fintype V] {G : SimpleGraph V} {r s : Rung V}
    (h : IsSquare G r s) :
    ((orientations G).filter (fun p => squareKey p.1 p.2 = squareKey r s)) = orbit r s := by
  classical
  ext p
  simp only [mem_filter, orientations, mem_univ, true_and]
  exact ⟨fun hp => (key_eq_iff_mem_orbit r s p.1 p.2).mp hp.2,
    fun hp => ⟨orbit_isSquare h hp, (key_eq_iff_mem_orbit r s p.1 p.2).mpr hp⟩⟩


/-- All original common roots of an unordered diagonal, including unused roots. -/
noncomputable def pairCodeg [Fintype V] (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨codeg G, codeg_comm G⟩

noncomputable def thinKey [Fintype V] (G : SimpleGraph V) (C : ℕ) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q => pairCodeg G p ≤ C ∧ pairCodeg G q ≤ C,
    fun _ _ => propext and_comm⟩

noncomputable def thinSquares [Fintype V] (G K : SimpleGraph V) (C : ℕ) :
    Finset (SquareKey V) := (squares K).filter (thinKey G C)

noncomputable def thinOrientations [Fintype V] (G K : SimpleGraph V) (C : ℕ) :
    Finset (Rung V × Rung V) :=
  (orientations K).filter fun p => thinKey G C (squareKey p.1 p.2)

@[simp] lemma thinKey_mk [Fintype V] (G : SimpleGraph V) (C : ℕ) (r s : Rung V) :
    thinKey G C (squareKey r s) ↔ codeg G r.1 s.2 ≤ C ∧ codeg G r.2 s.1 ≤ C := Iff.rfl

lemma thinSquares_eq_image [Fintype V] (G K : SimpleGraph V) (C : ℕ) :
    thinSquares G K C = (thinOrientations G K C).image (fun p => squareKey p.1 p.2) := by
  classical
  ext q
  simp only [thinSquares,thinOrientations,squares,mem_filter,mem_image]
  aesop

lemma thinOrientations_card [Fintype V] (G K : SimpleGraph V) (C : ℕ) :
    (thinOrientations G K C).card = 8 * (thinSquares G K C).card := by
  classical
  have hf (q : SquareKey V) (hq : q ∈ thinSquares G K C) :
      ((thinOrientations G K C).filter (fun p => squareKey p.1 p.2 = q)).card = 8 := by
    obtain ⟨hq,hthin⟩ := mem_filter.1 hq
    obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.1 hq
    have hs : IsSquare K r s := by simpa [orientations] using hp
    have he : ((thinOrientations G K C).filter (fun p => squareKey p.1 p.2 = squareKey r s)) =
        (orientations K).filter (fun p => squareKey p.1 p.2 = squareKey r s) := by
      ext p
      simp only [thinOrientations,mem_filter]
      constructor
      · intro h; exact ⟨h.1.1,h.2⟩
      · intro h; exact ⟨⟨h.1,h.2.symm ▸ hthin⟩,h.2⟩
    rw [he,fiber_eq_orbit hs,orbit_card hs]
  rw [card_eq_sum_card_image (fun p => squareKey p.1 p.2) (thinOrientations G K C),
    ← thinSquares_eq_image]
  rw [sum_congr rfl hf]
  simp [mul_comm]

lemma thinCell_iff_orientation [Fintype V] (G K : SimpleGraph V) (C : ℕ) (b a u v : V) :
    ThinCell G K C b a u v ↔
      IsSquare K (b,a) (v,u) ∧ thinKey G C (squareKey (b,a) (v,u)) := by
  constructor
  · rintro ⟨hbu,hav,hba,hbv,hua,huv,hc1,hc2⟩
    exact ⟨⟨hba.ne,hbv.ne,hbu,hav,hua.ne.symm,huv.ne.symm,hba,huv.symm,hbv,hua.symm⟩,
      hc1,hc2⟩
  · rintro ⟨⟨_,_,hbu,hav,_,_,hba,hvu,hbv,hau⟩,hc1,hc2⟩
    exact ⟨hbu,hav,hba,hbv,hau.symm,hvu.symm,hc1,hc2⟩

noncomputable def crossEdges (p q : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact (p.toFinset ×ˢ q.toFinset).image (fun e => s(e.1,e.2))

lemma crossEdges_comm (p q : Sym2 V) : crossEdges p q = crossEdges q p := by
  classical
  ext e
  constructor <;> rintro he
  all_goals
    obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.1 he
    exact mem_image.2 ⟨(y,x),mem_product.2 (mem_product.1 hxy).symm,(Sym2.eq_swap.trans he)⟩

noncomputable def squareEdges : SquareKey V → Finset (Sym2 V) :=
  Sym2.lift ⟨crossEdges,crossEdges_comm⟩

lemma squareEdges_key (r s : Rung V) : squareEdges (squareKey r s) =
    {s(r.1,r.2),s(s.1,s.2),s(r.1,s.1),s(r.2,s.2)} := by
  classical
  ext e
  simp only [squareEdges,squareKey,Sym2.lift_mk,crossEdges,Sym2.toFinset_mk_eq,
    mem_image,mem_product,mem_insert,mem_singleton,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,he⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [Sym2.eq_swap]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨r.1,r.2,⟨Or.inl rfl,Or.inl rfl⟩,rfl⟩
    · exact ⟨s.2,s.1,⟨Or.inr rfl,Or.inr rfl⟩,Sym2.eq_swap⟩
    · exact ⟨r.1,s.1,⟨Or.inl rfl,Or.inr rfl⟩,rfl⟩
    · exact ⟨s.2,r.2,⟨Or.inr rfl,Or.inl rfl⟩,Sym2.eq_swap⟩

lemma square_edges_subset [Fintype V] (K : SimpleGraph V) {q : SquareKey V}
    (hq : q ∈ squares K) : squareEdges q ⊆ K.edgeFinset := by
  classical
  obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.1 hq
  have hs : IsSquare K r s := by simpa [orientations] using hp
  rw [squareEdges_key]
  intro e he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact SimpleGraph.mem_edgeFinset.2 hs.2.2.2.2.2.2.1
  · exact SimpleGraph.mem_edgeFinset.2 hs.2.2.2.2.2.2.2.1
  · exact SimpleGraph.mem_edgeFinset.2 hs.2.2.2.2.2.2.2.2.1
  · exact SimpleGraph.mem_edgeFinset.2 hs.2.2.2.2.2.2.2.2.2

lemma square_restrict [Fintype V] (K H : SimpleGraph V) {q : SquareKey V}
    (hq : q ∈ squares K) (he : squareEdges q ⊆ H.edgeFinset) : q ∈ squares H := by
  classical
  obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.1 hq
  have hs : IsSquare K r s := by simpa [orientations] using hp
  apply mem_image.2
  refine ⟨(r,s),?_,rfl⟩
  simp only [orientations,mem_filter,mem_univ,true_and]
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,_⟩
  rw [squareEdges_key] at he
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_,?_,?_⟩
  · exact SimpleGraph.mem_edgeFinset.1 (he (by simp : s(r.1,r.2) ∈ _))
  · exact SimpleGraph.mem_edgeFinset.1 (he (by simp : s(s.1,s.2) ∈ _))
  · exact SimpleGraph.mem_edgeFinset.1 (he (by simp : s(r.1,s.1) ∈ _))
  · exact SimpleGraph.mem_edgeFinset.1 (he (by simp : s(r.2,s.2) ∈ _))

lemma thinSquares_mono [Fintype V] (G H K : SimpleGraph V) (C : ℕ) (hHK : H ≤ K) :
    thinSquares G H C ⊆ thinSquares G K C := by
  classical
  intro q hq
  obtain ⟨hq,hthin⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨square_restrict H K hq ((square_edges_subset H hq).trans
    (SimpleGraph.edgeFinset_mono hHK)),hthin⟩

end WeakSector
