import Submission.CtRing

/-! Read an arbitrary exact partition as oriented cyclic skeletons and singletons.
The positions, not merely the cycle indices, have distinct undirected edges. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

structure Tour (G : SimpleGraph V) where
  n : ℕ
  big : 3 ≤ n
  v : Fin n ↪ V
  step : ∀ i, G.Adj (v i) (v (rot i))

namespace Tour
variable (T : Tour G)
def edge (i : Fin T.n) := s(T.v i,T.v (rot i))

theorem edge_inj : Function.Injective T.edge := by
  intro i j h
  rcases Sym2.eq_iff.mp h with hh | hh
  · exact T.v.injective hh.1
  · have h1 := congrArg Fin.val (T.v.injective hh.1)
    have h2 := congrArg Fin.val (T.v.injective hh.2)
    rw [rot_val] at h1 h2
    have := T.big
    split_ifs at h1 h2 <;> omega
end Tour

private theorem read_walk {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ T : Tour G, ∀ e, e ∈ p.edges ↔ ∃ i, T.edge i = e := by
  let f : Fin p.length ↪ V := ⟨fun i => p.getVert i,fun i j h => Fin.ext
    (hp.getVert_injOn' (by change i.val ≤ _; omega) (by change j.val ≤ _; omega) h)⟩
  have nxt (i : Fin p.length) : f (rot i) = p.getVert (i.val+1) := by
    change p.getVert (rot i).val = _
    rw [rot_val]; split_ifs with h
    · rfl
    · rw [show i.val+1=p.length by omega,p.getVert_length,p.getVert_zero]
  let T : Tour G := ⟨_,hp.three_le_length,f,fun i => nxt i ▸ p.adj_getVert_succ i.isLt⟩
  refine ⟨T,fun e => ?_⟩
  induction e using Sym2.ind with
  | h x y =>
    rw [p.mk_mem_edges_iff_exists]; constructor
    · rintro ⟨i,hi,eq⟩
      exact ⟨⟨i,hi⟩,by change s(f ⟨i,hi⟩, f (rot ⟨i,hi⟩)) = _; rw [nxt]; exact eq⟩
    · rintro ⟨i,eq⟩; refine ⟨i.val,i.isLt,?_⟩
      change s(f i,f (rot i)) = _ at eq
      rwa [nxt] at eq

structure Parts (G : SimpleGraph V) where
  C : Type
  S : Type
  [fc : Fintype C]
  [fs : Fintype S]
  tour : C → Tour G
  single : S → G.edgeSet
  cinj : Function.Injective (fun ci : Σ c, Fin (tour c).n => (tour ci.1).edge ci.2)
  sinj : Function.Injective single
  apart : ∀ c i j, (tour c).edge i ≠ (single j).val
  cover : ∀ e ∈ G.edgeSet, (∃ c i, (tour c).edge i = e) ∨ ∃ j, (single j).val = e

attribute [instance] Parts.fc Parts.fs

/-- Works for any legal partition; in particular, the bound charges one part per quotient cycle. -/
theorem read_parts [Fintype V] (D : Finset G.Subgraph) (ok : ∀ H ∈ D, E184Base.IsCycleOrEdge H.coe)
    (dec : IsDecomposition G D) : ∃ T : Parts G, Fintype.card T.C + Fintype.card T.S = D.card := by
  classical
  let cyc (H : D) := ∃ t : Tour G, ∀ e, e ∈ H.val.edgeSet ↔ ∃ i, t.edge i = e
  let C := {H : D // cyc H}
  let S := {H : D // ¬cyc H}
  let t (c : C) := c.property.choose
  have tc (c : C) (e) : e ∈ c.val.val.edgeSet ↔ ∃ i, (t c).edge i = e := c.property.choose_spec e
  have sing (j : S) : ∃ e : G.edgeSet, j.val.val.edgeSet = {e.val} := by
    rcases (Audit184.piece_iff_ambient_cycle_or_edge _).1 (ok _ j.val.property) with ⟨v,p,hp,eq⟩ | ⟨e,he⟩
    · obtain ⟨T,hT⟩ := read_walk p hp
      exact (j.property ⟨T,fun e => by rw [← eq,Walk.edgeSet_toSubgraph]; exact hT e⟩).elim
    · exact ⟨⟨e,j.val.val.edgeSet_subset (he ▸ Set.mem_singleton e)⟩,he⟩
  let one (j : S) := (sing j).choose
  have one_mem (j : S) : (one j).val ∈ j.val.val.edgeSet := by rw [(sing j).choose_spec]; rfl
  have uniq (H K : D) {e} (h : e ∈ H.val.edgeSet) (k : e ∈ K.val.edgeSet) : H = K :=
    Subtype.ext (((Audit184.decomposition_iff_unique _).1 dec e (H.val.edgeSet_subset h)).unique
      ⟨H.property,h⟩ ⟨K.property,k⟩)
  refine ⟨⟨C,S,t,one,?_,?_,?_,?_⟩,?_⟩
  · intro ⟨c,i⟩ ⟨d,j⟩ eq
    have hh : c = d := Subtype.ext (uniq c.val d.val ((tc _ _).2 ⟨i,rfl⟩) ((tc _ _).2 ⟨j,eq.symm⟩))
    subst d; exact congrArg (Sigma.mk c) ((t c).edge_inj eq)
  · intro j k eq; exact Subtype.ext (uniq j.val k.val (one_mem j) (eq ▸ one_mem k))
  · intro c i j eq
    have hh := uniq c.val j.val ((tc _ _).2 ⟨i,eq⟩) (one_mem j)
    exact j.property (hh ▸ c.property)
  · intro e he
    obtain ⟨H,⟨hH,eh⟩,_⟩ := (Audit184.decomposition_iff_unique _).1 dec e he
    let h : D := ⟨H,hH⟩
    by_cases hc : cyc h
    · let c : C := ⟨h,hc⟩; exact Or.inl ⟨c,(tc c e).1 eh⟩
    · let j : S := ⟨h,hc⟩
      refine Or.inr ⟨j,?_⟩
      change e ∈ j.val.val.edgeSet at eh
      rw [(sing j).choose_spec] at eh; exact eh.symm
  · change Fintype.card {H : D // cyc H} + Fintype.card {H : D // ¬cyc H} = _
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _), Fintype.card_coe]

theorem optimal_parts [Fintype V] (G : SimpleGraph V) :
    ∃ T : Parts G, Fintype.card T.C + Fintype.card T.S ≤ q G := by
  obtain ⟨D,ok,h,hsize⟩ := fits_q G
  obtain ⟨T,eq⟩ := read_parts D ok h
  exact ⟨T,eq.le.trans (by exact_mod_cast hsize)⟩
end
end EG.Ct
