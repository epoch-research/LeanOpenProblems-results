import Submission.RouteLabels

/-! Reserve one edge, per demand word, in each witnessed unordered label fiber.
This reserves enough for its simple label itinerary without having to reserve for
multiplicities in the original word. -/
namespace EG184.RouteProof
open Finset
noncomputable section
open scoped Classical

def inside (E : Edges) (V : Finset ℕ) : Edges := E ∩ V.sym2

lemma mem_inside {E V x y} : s(x,y) ∈ inside E V ↔ s(x,y) ∈ E ∧ x ∈ V ∧ y ∈ V := by
  rw [inside,mem_inter,mk_mem_sym2_iff]

lemma word_sub {E V h} (M : PathPack E V h) {p} (hp : p ∈ M.paths) : pathEdges p ⊆ E :=
  fun _ he => M.cover ▸ mem_biUnion.mpr ⟨p,hp,he⟩

/-- The data needed by the lifting construction. -/
structure Reserved (L : Finset (List ℕ)) (f : ℕ → ℕ) (P : Edges) where
  Q : List ℕ → Edges
  sub : ∀ p, Q p ⊆ P
  disj : (L : Set (List ℕ)).PairwiseDisjoint Q
  cross : ∀ p ∈ L, ∀ i j, i ≠ j → Witness f p i j →
    ∃ x y, s(x,y) ∈ Q p ∧ f x = i ∧ f y = j

private def ordered (G : Edges) (V : Finset ℕ) (f : ℕ → ℕ) (i j : ℕ) :=
  (V ×ˢ V).filter fun xy => f xy.1 = i ∧ f xy.2 = j ∧ s(xy.1,xy.2) ∈ G

private lemma mem_ordered {G V f i j} {d : ℕ × ℕ} : d ∈ ordered G V f i j ↔
    d.1 ∈ V ∧ d.2 ∈ V ∧ f d.1 = i ∧ f d.2 = j ∧ s(d.1,d.2) ∈ G := by
  rcases d with ⟨x,y⟩
  simp only [ordered,mem_filter,mem_product,and_assoc]

variable {E : Edges} {U S : Finset ℕ} {f : ℕ → ℕ} {k h : ℕ}

/-- An injection of finite sets, as a total function arbitrary off its domain. -/
private lemma assign {α β : Type*} [Inhabited β] (L : Finset α) (F : Finset β)
    (hc : L.card ≤ F.card) : ∃ g : α → β, Set.MapsTo g ↑L ↑F ∧ Set.InjOn g ↑L := by
  obtain ⟨u : L ↪ F⟩ := Function.Embedding.nonempty_of_card_le (α := L) (β := F) (by simpa using hc)
  let g (p : α) := if hp : p ∈ L then (u ⟨p,hp⟩).val else default
  refine ⟨g,fun p hp => ?_,fun p hp q hq he => ?_⟩
  · change p ∈ L at hp
    change g p ∈ F
    simpa only [g,dif_pos hp] using (u ⟨p,hp⟩).property
  · change p ∈ L at hp
    change q ∈ L at hq
    have hh : (u ⟨p,hp⟩).val = (u ⟨q,hq⟩).val := by simpa only [g,dif_pos hp,dif_pos hq] using he
    exact congrArg Subtype.val (u.injective (Subtype.ext hh))

private def uses (L : Finset (List ℕ)) (f : ℕ → ℕ) (i j : ℕ) := L.filter fun p => Witness f p i j

private lemma assign_pair (V : Supplies E U S f k h) (hIU : V.I ⊆ U)
    (M : PathPack (inside E V.I) V.I h) (i j : ℕ) (hne : i ≠ j) :
    ∃ g : List ℕ → ℕ × ℕ,
      Set.MapsTo g ↑(uses M.paths f i j) ↑(ordered V.P (S \ V.I) f i j) ∧
      Set.InjOn g ↑(uses M.paths f i j) := by
  let L := uses M.paths f i j
  have hw (p) (hp : p ∈ L) : ∃ d ∈ ordered E V.I f i j, s(d.1,d.2) ∈ pathEdges p := by
    obtain ⟨hp,x,y,he,hi,hj⟩ := mem_filter.mp hp
    obtain ⟨hE,hx,hy⟩ := mem_inside.mp (word_sub M hp he)
    exact ⟨(x,y),mem_ordered.mpr ⟨hx,hy,hi,hj,hE⟩,he⟩
  choose! d hm he using hw
  have hd : L.card ≤ (ordered E V.I f i j).card := by
    apply card_le_card_of_injOn d hm
    intro p hp q hq heq
    apply M.disj.elim (mem_filter.mp hp).1 (mem_filter.mp hq).1
    intro hh
    have hh₁ := he p hp
    rw [heq] at hh₁
    exact disjoint_left.mp hh hh₁ (he q hq)
  have hg : L.card ≤ h*U.card :=
    (card_filter_le ..).trans (M.card_le.trans (Nat.mul_le_mul_left _ (card_le_card hIU)))
  exact assign _ _ ((le_min hd hg).trans (V.enough i j hne))

/-- Put all oriented reservations in one edge set per demand. The ordering of
labels is used only for allocation; the crossing may be taken in either direction. -/
theorem reserve (V : Supplies E U S f k h) (hIU : V.I ⊆ U)
    (M : PathPack (inside E V.I) V.I h) : Nonempty (Reserved M.paths f V.P) := by
  choose! g hm hi using assign_pair V hIU M
  let edge (i j : ℕ) (p : List ℕ) : Edge := s((g i j p).1,(g i j p).2)
  let Q (p : List ℕ) := V.P.filter fun e => ∃ i j, i < j ∧ p ∈ uses M.paths f i j ∧ edge i j p = e
  have spec {i j p} (hlt : i < j) (hp : p ∈ uses M.paths f i j) :=
    mem_ordered.mp (hm i j hlt.ne hp)
  have canon {p i j} (hlt : i < j) (hp : p ∈ uses M.paths f i j) :
      (edge i j p).map f = s(i,j) := by
    obtain ⟨_,_,ha,hb,_⟩ := spec hlt hp
    simp only [edge,Sym2.map_mk,ha,hb]
  have cross {p i j} (hp : p ∈ M.paths) (hlt : i < j) (hw : Witness f p i j) :
      ∃ x y, s(x,y) ∈ Q p ∧ f x = i ∧ f y = j := by
    have hh : p ∈ uses M.paths f i j := mem_filter.mpr ⟨hp,hw⟩
    obtain ⟨_,_,ha,hb,he⟩ := spec hlt hh
    exact ⟨_,_,mem_filter.mpr ⟨he,i,j,hlt,hh,rfl⟩,ha,hb⟩
  refine ⟨⟨Q,fun _ => filter_subset ..,?_,?_⟩⟩
  · intro p _ q _ hpq
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨_,i,j,hij,hp,rfl⟩ := mem_filter.mp h₁
    obtain ⟨_,u,v,huv,hq,he⟩ := mem_filter.mp h₂
    have hh := (canon huv hq).symm.trans ((congrArg (Sym2.map f) he).trans (canon hij hp))
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply hpq
      apply hi _ _ hij.ne hp hq
      rcases Sym2.eq_iff.mp he.symm with ⟨h₁,h₂⟩|⟨h₁,_⟩
      · exact Prod.ext h₁ h₂
      · have ha := (spec hij hp).2.2.1
        have hb := (spec hij hq).2.2.2.1
        exact (hij.ne (ha.symm.trans ((congrArg f h₁).trans hb))).elim
    · omega
  · intro p hp i j hne hw
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact cross hp hlt hw
    · obtain ⟨x,y,he,hx,hy⟩ := cross hp hlt hw.symm
      exact ⟨y,x,Sym2.eq_swap (a := x) (b := y) ▸ he,hy,hx⟩

end
end EG184.RouteProof
