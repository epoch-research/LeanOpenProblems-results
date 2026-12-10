import Submission.DenseItin

/-!
# Assigning the bridge reservoirs

We reserve a bridge for every client that crosses an interface at all, not just
those whose shortened itinerary retains that interface. The larger set still
injects into the original crossing edges. Reservations are made in increasing
label order and are reversed only when realizing a dart.
-/

open SimpleGraph Finset

namespace EGDense.TripAux

variable {V L ι : Type*} [Fintype V]

/-- Clients having at least one crossing witness for an ordered label pair. -/
abbrev Users {J : SimpleGraph V} (lab : V → L) (p : ι → PathItem J) (a c : L) :=
  {i : ι // Uses lab (p i).walk a c}

open Classical in
/-- One physical crossing witness for each client; disjoint walks give an injection. -/
theorem users_card_le_between [Fintype ι] {J : SimpleGraph V} (lab : V → L) (p : ι → PathItem J)
    (hd : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet) (a c : L) :
    Fintype.card (Users lab p a c) ≤ (between J lab a c).card := by
  classical
  have pick (i : Users lab p a c) : ∃ e : between J lab a c,
      s(e.val.1, e.val.2) ∈ (p i.val).walk.edgeSet := by
    obtain ⟨e, he, hw⟩ := i.property
    exact ⟨⟨e,he⟩,hw⟩
  choose f hf using pick
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro i j heq
  apply Subtype.ext
  by_contra hne
  have hi := hf i
  rw [heq] at hi
  exact Set.disjoint_left.mp (hd hne) hi (hf j)

variable {G : SimpleGraph V} {b : ℕ} {C : CellData G b} {F : FanData G b C} {T : Finset V}
variable (s : Sample G b C F T) (p : ι → PathItem s.client)

/-- All the reservations, as a separate embedding on each increasing interface. -/
abbrev Allocation := ∀ a c : Fin (b^4), a < c → Users C.lab p a c ↪ ↥(s.bridge a c)

theorem exists_allocation [Fintype ι]
    (hd : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet)
    (hn : Fintype.card ι ≤ 8 * Fintype.card V) : Nonempty (Allocation s p) := by
  classical
  refine ⟨fun a c hac ↦ Classical.choice (Function.Embedding.nonempty_of_card_le ?_)⟩
  rw [Fintype.card_coe]
  apply le_trans _ (s.supply a c hac)
  exact le_min (users_card_le_between C.lab p hd a c) ((Fintype.card_subtype_le _).trans hn)

variable {s p}

/-- The increasing, physical edge assigned to a single user of an interface. -/
def ticket (A : Allocation s p) {a c : Fin (b^4)} (hac : a < c) {i : ι}
    (u : Uses C.lab (p i).walk a c) : V × V := (A a c hac ⟨i,u⟩).val

theorem ticket_mem (A : Allocation s p) {a c : Fin (b^4)} (hac : a < c) {i : ι}
    (u : Uses C.lab (p i).walk a c) : ticket A hac u ∈ s.bridge a c :=
  (A a c hac ⟨i,u⟩).property

private theorem ticket_labels (A : Allocation s p) {a c : Fin (b^4)} (hac : a < c) {i : ι}
    (u : Uses C.lab (p i).walk a c) :
    C.lab (ticket A hac u).1 = a ∧ C.lab (ticket A hac u).2 = c := by
  have h := mem_between.mp (s.bridge_sub (ticket_mem A hac u)).1
  exact ⟨h.1,h.2.1⟩

omit [Fintype V] in
private theorem eq_of_increasing {lab : V → L} [LinearOrder L] {e f : V × V}
    (he : lab e.1 < lab e.2) (hf : lab f.1 < lab f.2) (h : s(e.1,e.2) = s(f.1,f.2)) :
    e = f := by
  rcases Sym2.mk_eq_mk_iff.mp h with h | rfl
  · exact h
  · exact (not_lt_of_gt hf he).elim

/-- A reserved undirected physical edge determines its reserving client: its labels
recover its interface, and the embedding on that interface recovers the client. -/
private theorem ticket_index (A : Allocation s p) {a c a' c' : Fin (b^4)}
    {hac : a < c} {hac' : a' < c'} {i j : ι} (u : Uses C.lab (p i).walk a c)
    (u' : Uses C.lab (p j).walk a' c')
    (h : s((ticket A hac u).1,(ticket A hac u).2) = s((ticket A hac' u').1,(ticket A hac' u').2)) :
    i = j := by
  obtain ⟨hl,hr⟩ := ticket_labels A hac u
  obtain ⟨hl',hr'⟩ := ticket_labels A hac' u'
  have he := eq_of_increasing (lab := C.lab) (by rwa [hl,hr]) (by rwa [hl',hr']) h
  have haa : a = a' := hl.symm.trans ((congrArg (fun e : V × V ↦ C.lab e.1) he).trans hl')
  have hcc : c = c' := hr.symm.trans ((congrArg (fun e : V × V ↦ C.lab e.2) he).trans hr')
  subst a' c'
  have hi : (⟨i,u⟩ : Users C.lab p a c) = ⟨j,u'⟩ := (A a c hac).injective (Subtype.ext he)
  exact congrArg Subtype.val hi

/-- Follow the dart, reversing the canonical bridge if necessary. -/
def port (A : Allocation s p) (i : ι) (d : (labelGraph C.lab (p i).walk).Dart) : V × V :=
  if h : d.fst < d.snd then ticket A h d.adj.2
  else (ticket A (lt_of_le_of_ne (le_of_not_gt h) d.snd_ne_fst) d.adj.2.symm).swap

theorem port_labels (A : Allocation s p) (i : ι) (d : (labelGraph C.lab (p i).walk).Dart) :
    C.lab (port A i d).1 = d.fst ∧ C.lab (port A i d).2 = d.snd := by
  unfold port
  split_ifs with h
  · exact ticket_labels A h d.adj.2
  · obtain ⟨hr,hl⟩ := ticket_labels A (lt_of_le_of_ne (le_of_not_gt h) d.snd_ne_fst) d.adj.2.symm
    exact ⟨hl,hr⟩

private theorem port_ticket (A : Allocation s p) (i : ι) (d : (labelGraph C.lab (p i).walk).Dart) :
    ∃ (a c : Fin (b^4)) (hac : a < c) (u : Uses C.lab (p i).walk a c),
      port A i d = ticket A hac u ∨ port A i d = (ticket A hac u).swap := by
  unfold port
  split_ifs with h
  · exact ⟨_,_,h,d.adj.2,Or.inl rfl⟩
  · exact ⟨_,_,lt_of_le_of_ne (le_of_not_gt h) d.snd_ne_fst,d.adj.2.symm,Or.inr rfl⟩

theorem port_disjoint (A : Allocation s p) {i j : ι} (hne : i ≠ j)
    (d : (labelGraph C.lab (p i).walk).Dart) (d' : (labelGraph C.lab (p j).walk).Dart) :
    s((port A i d).1,(port A i d).2) ≠ s((port A j d').1,(port A j d').2) := by
  obtain ⟨a,c,hac,u,he⟩ := port_ticket A i d
  obtain ⟨a',c',hac',u',hf⟩ := port_ticket A j d'
  intro h
  exact hne (ticket_index A u u'
    ((Sym2.mk_eq_mk_iff.mpr he).symm.trans (h.trans (Sym2.mk_eq_mk_iff.mpr hf))))

/-- Membership in a sampled bridge reservoir, allowing reversal. -/
def Supplied (s : Sample G b C F T) (e : V × V) : Prop :=
  ∃ a c, a < c ∧ (e ∈ s.bridge a c ∨ e.swap ∈ s.bridge a c)

theorem port_supplied (A : Allocation s p) (i : ι) (d : (labelGraph C.lab (p i).walk).Dart) :
    Supplied s (port A i d) := by
  obtain ⟨a,c,hac,u,he⟩ := port_ticket A i d
  refine ⟨a,c,hac,?_⟩
  rcases he with h | h
  · exact Or.inl (h ▸ ticket_mem A hac u)
  · exact Or.inr (by rw [h, Prod.swap_swap]; exact ticket_mem A hac u)

private theorem bridge_ok {a c : Fin (b^4)} {e : V × V} (hac : a < c) (h : e ∈ s.bridge a c) :
    G.Adj e.1 e.2 ∧ e.1 ∉ s.S ∧ e.2 ∉ s.S ∧ C.lab e.1 ≠ C.lab e.2 := by
  obtain ⟨he,h₁,h₂⟩ := s.bridge_sub h
  obtain ⟨ha,hc,hadj⟩ := mem_between.mp he
  exact ⟨hadj,h₁,h₂,by rw [ha,hc]; exact hac.ne⟩

theorem Supplied.ok {e : V × V} (h : Supplied s e) :
    G.Adj e.1 e.2 ∧ e.1 ∉ s.S ∧ e.2 ∉ s.S ∧ C.lab e.1 ≠ C.lab e.2 := by
  rcases h with ⟨a,c,hac,h | h⟩
  · exact bridge_ok hac h
  · obtain ⟨hadj,h₂,h₁,hne⟩ := bridge_ok hac h
    exact ⟨hadj.symm,h₁,h₂,hne.symm⟩

end EGDense.TripAux
