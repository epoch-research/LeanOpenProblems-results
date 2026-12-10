import Submission.RoutePool

/-! Admissible connector edges for one demand. A vertex of `S` is active
only as a demand end or as the end of a pool edge reserved by this demand. -/
namespace EG184.RouteProof
open Finset
noncomputable section
open scoped Classical

structure Scheme (E : Edges) (U T : Finset ℕ) (k h : ℕ) where
  B : Blocks E U T k
  V : Supplies E U B.S B.f k h
  M : PathPack (inside E V.I) V.I h
  R : Reserved M.paths B.f V.P

variable {E : Edges} {U T : Finset ℕ} {k h : ℕ}
namespace Scheme
variable (N : Scheme E U T k h)

def EndAt (p : List ℕ) (x : ℕ) : Prop := p.head? = some x ∨ p.getLast? = some x

def Active (p : List ℕ) (x : ℕ) : Prop := EndAt p x ∨ (nb (N.R.Q p) x).Nonempty

lemma active_edge {p x y} (he : s(x,y) ∈ N.R.Q p) : N.Active p x ∧ N.Active p y :=
  ⟨Or.inr ⟨y,mem_nb.mpr he⟩,Or.inr ⟨x,mem_nb.mpr (Sym2.eq_swap (a := x) (b := y) ▸ he)⟩⟩

lemma port_mem {p x y} (he : s(x,y) ∈ N.R.Q p) : x ∈ N.B.S \ N.V.I ∧ y ∈ N.B.S \ N.V.I :=
  let H := N.V.ports x y (N.R.sub p he); ⟨H.1,H.2.1⟩

lemma Active.in_S {p x} (hp : p ∈ N.M.paths) (hx : N.Active p x) : x ∈ N.B.S := by
  rcases hx with (he|he)|⟨y,hy⟩
  · exact N.V.subS (N.M.supported _ hp (List.mem_toFinset.mpr (List.mem_of_mem_head? he)))
  · exact N.V.subS (N.M.supported _ hp (List.mem_toFinset.mpr (List.mem_of_mem_getLast? he)))
  · exact (mem_sdiff.mp (N.port_mem (mem_nb.mp hy)).1).1

lemma Active.end_of_mem {p x} (hx : N.Active p x) (hI : x ∈ N.V.I) : EndAt p x := by
  rcases hx with he|⟨y,hy⟩
  · exact he
  · exact ((mem_sdiff.mp (N.port_mem (mem_nb.mp hy)).1).2 hI).elim

/-- Paths active at `x` through the pool inject into its pool neighbors.
The endpoint paths are counted by the independent `PathPack.ends` bound. -/
lemma active_count (x : ℕ) : (N.M.paths.filter (fun p => N.Active p x)).card ≤ h + k^8 := by
  let W := N.M.paths.filter fun p => (nb (N.R.Q p) x).Nonempty
  have hw (p) (hp : p ∈ W) : ∃ y, s(x,y) ∈ N.R.Q p := by
    obtain ⟨y,hy⟩ := (mem_filter.mp hp).2
    exact ⟨y,mem_nb.mp hy⟩
  choose! y hy using hw
  have hW : W.card ≤ (nb N.V.P x).card := by
    apply card_le_card_of_injOn y (fun p hp => mem_nb.mpr (N.R.sub p (hy p hp)))
    intro p hp q hq heq
    apply N.R.disj.elim (mem_filter.mp hp).1 (mem_filter.mp hq).1
    intro hd
    have he := hy p hp
    rw [heq] at he
    exact disjoint_left.mp hd he (hy q hq)
  let L := N.M.paths.filter fun p => p.head? = some x ∨ p.getLast? = some x
  have sub : (N.M.paths.filter fun p => N.Active p x) ⊆ L ∪ W := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    rcases hh with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
  exact (card_le_card sub).trans ((card_union_le L W).trans (Nat.add_le_add (N.M.ends x) (hW.trans (N.V.cap x))))

/-- Reservoir edges always run from an active vertex to `A`. -/
def links (p : List ℕ) : Edges := E.filter fun e => ∃ x a, N.Active p x ∧ a ∈ N.B.A ∧ s(x,a) = e

def allowed (p : List ℕ) : Edges := N.R.Q p ∪ N.links p

lemma allowed_sub (p) : N.allowed p ⊆ E := union_subset ((N.R.sub p).trans N.V.subE) (filter_subset ..)

lemma pool_not_link {p e} (he : e ∈ N.links p) : e ∉ N.V.P := by
  obtain ⟨_,x,a,_,ha,rfl⟩ := mem_filter.mp he
  intro hP
  exact disjoint_left.mp N.B.sep (mem_sdiff.mp (N.V.ports x a hP).2.1).1 ha

lemma active_of_allowed {p x y} (hx : x ∈ N.B.S) (he : s(x,y) ∈ N.allowed p) : N.Active p x := by
  rcases mem_union.mp he with hQ|hL
  · exact (N.active_edge hQ).1
  · obtain ⟨_,v,a,hv,ha,heq⟩ := mem_filter.mp hL
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hv
    · exact (disjoint_left.mp N.B.sep hx ha).elim

lemma no_internal (p) {x y} (hx : x ∈ N.V.I) (hy : y ∈ N.V.I) : s(x,y) ∉ N.allowed p := by
  intro he
  rcases mem_union.mp he with hQ|hL
  · exact (mem_sdiff.mp (N.port_mem hQ).1).2 hx
  · obtain ⟨_,v,a,_,ha,heq⟩ := mem_filter.mp hL
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact disjoint_left.mp N.B.sep (N.V.subS hy) ha
    · exact disjoint_left.mp N.B.sep (N.V.subS hx) ha

lemma pool_disjoint_allowed {p q} (hp : p ∈ N.M.paths) (hq : q ∈ N.M.paths) (hne : p ≠ q) :
    Disjoint (N.R.Q p) (N.allowed q) := by
  apply disjoint_left.mpr
  intro e he h'
  rcases mem_union.mp h' with hQ|hL
  · exact disjoint_left.mp (N.R.disj hp hq hne) he hQ
  · exact N.pool_not_link hL (N.R.sub p he)

structure Finished (p : List ℕ) (D : Edges) : Prop where
  sub : D ⊆ N.allowed p
  cap : ∀ x, deg D x ≤ 2
  cycle : Sol (pathEdges p ∪ D) 1

/-- A completed simple connector contributes at most two forbidden neighbors,
and none at all at an inactive vertex of `S`. -/
lemma used_degree {F : Finset (List ℕ)} (hF : F ⊆ N.M.paths) {H : List ℕ → Edges}
    (hH : ∀ p ∈ F, N.Finished p (H p)) {x} (hx : x ∈ N.B.S) :
    deg (F.biUnion H) x ≤ (h + k^8) * 2 := by
  let W := F.filter fun p => N.Active p x
  have hW : W.card ≤ h + k^8 := (card_le_card (filter_subset_filter _ hF)).trans (N.active_count x)
  have sub : nb (F.biUnion H) x ⊆ W.biUnion (fun p => nb (H p) x) := by
    intro y hy
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp (mem_nb.mp hy)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,N.active_of_allowed hx ((hH p hp).sub he)⟩,mem_nb.mpr he⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul W _ 2
    (fun p hp => (hH p (mem_filter.mp hp).1).cap x)).trans (Nat.mul_le_mul_right 2 hW))

end Scheme
end
end EG184.RouteProof
