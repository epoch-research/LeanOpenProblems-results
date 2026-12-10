import Submission.PortAPI
import Submission.Enrich

/-! The numerical port quotient.  The projection need not be injective on vertices,
but is injective on the active edges, even with their orientation specified. -/
namespace E184.Lift

abbrev light (T : Nodes) (cs : List Nodes) := carriers cs \ T
abbrev actual (v T : Nodes) (cs : List Nodes) := (v \ carriers cs) ∪ T

/-- A labelled quotient, including the isolated ports of empty fibers. -/
structure Model (v T : Nodes) (cs : List Nodes) (E : Edges) where
  w : Nodes
  proj : ℕ → ℕ
  port : Nodes → ℕ
  graph : IsGraph v E
  vertices : w = actual v T cs ∪ cs.toFinset.image port
  fresh : ∀ c, port c ∉ v
  distinct : Function.Injective port
  onActual : ∀ x ∈ actual v T cs, proj x = x
  size : w.card ≤ (actual v T cs).card + cs.length
  into : ∀ x ∈ v, proj x ∈ w
  onLight : ∀ c ∈ cs, ∀ x ∈ c \ T, proj x = port c
  collision : ∀ {x y}, x ∈ v → y ∈ v → proj x = proj y → x ≠ y →
    ∃ c ∈ cs, x ∈ c \ T ∧ y ∈ c \ T
  noLoop : ∀ {x y}, s(x,y) ∈ E → proj x ≠ proj y
  aligned : ∀ {x y u t}, s(x,y) ∈ E → s(u,t) ∈ E →
    proj x = proj u → proj y = proj t → x = u ∧ y = t

theorem light_of_core {T c : Nodes} {cs : List Nodes} {x : ℕ} (hc : c ∈ cs)
    (hx : x ∈ c \ T) : x ∈ light T cs :=
  Finset.mem_sdiff.mpr ⟨Enrich.mem_carriers.mpr ⟨c, hc, (Finset.mem_sdiff.mp hx).1⟩,
    (Finset.mem_sdiff.mp hx).2⟩

theorem not_actual_of_light {v T : Nodes} {cs : List Nodes} {x : ℕ} (hx : x ∈ light T cs) :
    x ∉ actual v T cs := by
  obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hx
  intro h
  exact (Finset.mem_union.mp h).elim (fun k => (Finset.mem_sdiff.mp k).2 hs) ht

theorem buildModel (v T : Nodes) (cs : List Nodes) (E : Edges) (hg : IsGraph v E)
    (hd : cs.Pairwise Disjoint) (sub : ∀ c ∈ cs, c ⊆ v ∧ c.Nonempty) (hT : T ⊆ carriers cs)
    (hcut : cut E (light T cs) (light T cs) = ∅)
    (one : ∀ c ∈ cs, ∀ y ∈ actual v T cs, (nbrs (c \ T) E y).card ≤ 1) :
    Nonempty (Model v T cs E) := by
  classical
  let S := carriers cs
  let D := actual v T cs
  let port := fun c : Nodes => v.sup id + 1 + Encodable.encode c
  let w := D ∪ cs.toFinset.image port
  let own (x : ℕ) := if h : x ∈ S then (Enrich.mem_carriers.mp h).choose else ∅
  let φ := fun x : ℕ => if x ∈ light T cs then port (own x) else x
  have fresh (c : Nodes) : port c ∉ v := by
    intro h
    have := Finset.le_sup (f := id) h
    change v.sup id + 1 + Encodable.encode c ≤ v.sup id at this
    omega
  have inj : Function.Injective port := fun c d h => Encodable.encode_injective (Nat.add_left_cancel h)
  have owner {x : ℕ} (h : x ∈ S) : own x ∈ cs ∧ x ∈ own x := by
    simpa only [own, dif_pos h] using (Enrich.mem_carriers.mp h).choose_spec
  have onL (c : Nodes) (hc : c ∈ cs) (x : ℕ) (hx : x ∈ c \ T) : φ x = port c := by
    have h := light_of_core hc hx
    obtain ⟨hc', hx'⟩ := owner (Finset.mem_sdiff.mp h).1
    have eq : own x = c := by
      by_contra ne
      exact Finset.disjoint_left.mp (hd.set_pairwise hc' hc ne) hx' (Finset.mem_sdiff.mp hx).1
    simp only [φ, if_pos h, eq]
  have atL {x : ℕ} (hx : x ∈ light T cs) : ∃ c ∈ cs, x ∈ c \ T ∧ φ x = port c := by
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨c, hc, hxc⟩ := Enrich.mem_carriers.mp hs
    exact ⟨c, hc, Finset.mem_sdiff.mpr ⟨hxc,ht⟩, onL c hc x (Finset.mem_sdiff.mpr ⟨hxc,ht⟩)⟩
  have casesV {x : ℕ} (hx : x ∈ v) : x ∈ D ∨ x ∈ light T cs := by
    simp only [D, actual, light, Finset.mem_union, Finset.mem_sdiff, hx, true_and]
    tauto
  have Dsub : D ⊆ v := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · obtain ⟨c, hc, hxc⟩ := Enrich.mem_carriers.mp (hT h)
      exact (sub c hc).1 hxc
  have idD {x : ℕ} (hx : x ∈ D) : φ x = x := by
    apply if_neg
    exact fun h => not_actual_of_light h hx
  have singletonFiber {x y : ℕ} (hx : x ∈ D) (hy : y ∈ v) (hh : φ x = φ y) : x = y := by
    rw [idD hx] at hh
    rcases casesV hy with h | h
    · rwa [idD h] at hh
    · obtain ⟨c, _, _, eq⟩ := atL h
      exact (fresh c (hh.trans eq ▸ Dsub hx)).elim
  have collision {x y : ℕ} (hx : x ∈ v) (hy : y ∈ v) (hh : φ x = φ y) (ne : x ≠ y) :
      ∃ c ∈ cs, x ∈ c \ T ∧ y ∈ c \ T := by
    rcases casesV hx with h | h
    · exact (ne (singletonFiber h hy hh)).elim
    rcases casesV hy with h' | h'
    · exact (ne (singletonFiber h' hx hh.symm).symm).elim
    obtain ⟨c, hc, hx', eq⟩ := atL h
    obtain ⟨d, _, hy', eq'⟩ := atL h'
    obtain rfl := inj (eq.symm.trans (hh.trans eq'))
    exact ⟨_, hc, hx', hy'⟩
  have meets {x y : ℕ} (he : s(x,y) ∈ E) : x ∈ D ∨ y ∈ D := by
    rcases casesV (hg he).1 with h | h
    · exact Or.inl h
    rcases casesV (hg he).2.1 with h' | h'
    · exact Or.inr h'
    have hh := mem_cut_pair.mpr (And.intro he (Or.inl (And.intro h h')))
    rw [hcut] at hh
    exact (Finset.notMem_empty _ hh).elim
  have nbrUnique {a x y : ℕ} (ha : a ∈ D) (hx : s(a,x) ∈ E) (hy : s(a,y) ∈ E)
      (hh : φ x = φ y) : x = y := by
    by_contra ne
    obtain ⟨c, hc, hx', hy'⟩ := collision (hg hx).2.1 (hg hy).2.1 hh ne
    exact ne (Finset.card_le_one.mp (one c hc a ha) x (mem_nbrs.mpr ⟨hx',hx⟩) y
      (mem_nbrs.mpr ⟨hy',hy⟩))
  refine ⟨{ w := w, proj := φ, port := port, graph := hg, vertices := rfl,
            fresh := fresh, distinct := inj, onActual := fun _ hx => idD hx, size := ?_, into := ?_,
            onLight := onL, collision := collision, noLoop := ?_, aligned := ?_ }⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans cs.toFinset_card_le) _)
  · intro x hx
    rcases casesV hx with h | h
    · rw [idD h]; exact Finset.mem_union_left _ h
    · obtain ⟨c, hc, _, eq⟩ := atL h
      exact Finset.mem_union_right _ (eq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hc))
  · intro x y he h
    rcases meets he with h' | h'
    · exact (hg he).2.2 (singletonFiber h' (hg he).2.1 h)
    · exact (hg he).2.2 (singletonFiber h' (hg he).1 h.symm).symm
  · intro x y u t he he' hx hy
    rcases meets he with h | h
    · obtain rfl := singletonFiber h (hg he').1 hx
      exact ⟨rfl, nbrUnique h he he' hy⟩
    · obtain rfl := singletonFiber h (hg he').2.1 hy
      rw [Sym2.eq_swap (a := x) (b := y)] at he
      rw [Sym2.eq_swap (a := u) (b := y)] at he'
      exact ⟨nbrUnique h he he' hx, rfl⟩

namespace Model
variable {v T : Nodes} {cs : List Nodes} {E : Edges} (M : Model v T cs E)

def edges : Edges := E.image (Sym2.map M.proj)
def pull (b : Edges) : Edges := E.filter (fun e => Sym2.map M.proj e ∈ b)

theorem faithful : Set.InjOn (Sym2.map M.proj) ↑E := by
  intro e he e' he' h
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction e' using Sym2.inductionOn with
    | _ u t =>
      rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨rfl,rfl⟩ := M.aligned he he' hx hy
        rfl
      · rw [Sym2.eq_swap (a := u) (b := t)] at he' ⊢
        obtain ⟨rfl,rfl⟩ := M.aligned he he' hx hy
        rfl

theorem card_edges : M.edges.card = E.card := Finset.card_image_of_injOn M.faithful

theorem lift {a b : ℕ} (h : s(a,b) ∈ M.edges) :
    ∃ x y, s(x,y) ∈ E ∧ M.proj x = a ∧ M.proj y = b := by
  obtain ⟨e, he, h⟩ := Finset.mem_image.mp h
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,he,rfl,rfl⟩
    · exact ⟨_,_,Sym2.eq_swap ▸ he,rfl,rfl⟩

theorem uniqueLift {a b : ℕ} (h : s(a,b) ∈ M.edges) :
    ∃! p : ℕ × ℕ, s(p.1,p.2) ∈ E ∧ M.proj p.1 = a ∧ M.proj p.2 = b := by
  obtain ⟨x,y,he,rfl,rfl⟩ := M.lift h
  refine ⟨(x,y), ⟨he,rfl,rfl⟩, ?_⟩
  rintro ⟨u,t⟩ ⟨he',hu,ht⟩
  exact Prod.ext (M.aligned he' he hu ht).1 (M.aligned he' he hu ht).2

theorem isGraph : IsGraph M.w M.edges := by
  intro a b he
  obtain ⟨x,y,h,rfl,rfl⟩ := M.lift he
  exact ⟨M.into x (M.graph h).1, M.into y (M.graph h).2.1, M.noLoop h⟩

/-- Pulling a tiling back along the edge map preserves tiling. -/
theorem pull_tiles {bs : List Edges} (ht : Tiles bs M.edges) : Tiles (bs.map M.pull) E := by
  constructor
  · exact List.pairwise_map.mpr (ht.1.imp fun h => Finset.disjoint_left.mpr fun _ ha hb =>
      Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  · ext e
    constructor
    · intro h
      obtain ⟨_, h, he⟩ := mem_union_iff.mp h
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact (Finset.mem_filter.mp he).1
    · intro he
      have hm : Sym2.map M.proj e ∈ M.edges := Finset.mem_image_of_mem _ he
      rw [← ht.2] at hm
      obtain ⟨b, hb, h⟩ := mem_union_iff.mp hm
      exact mem_union_iff.mpr ⟨_, List.mem_map_of_mem hb, Finset.mem_filter.mpr ⟨he,h⟩⟩

end Model
end E184.Lift
