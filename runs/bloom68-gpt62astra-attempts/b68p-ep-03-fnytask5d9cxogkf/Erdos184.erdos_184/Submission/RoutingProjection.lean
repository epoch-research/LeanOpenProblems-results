import Submission.BandGoals
import Submission.IncBound

/-! The projection forgets the middle. The physical ledger, in contrast, retains
both legs, and can be partitioned across colours even if a middle has several colours. -/
namespace EG.Bands.Routing
open Finset
variable {V : Type*} [DecidableEq V]

/-- Positions of a family of routed incidences, either before or after restriction
of the row side to a colour class. -/
structure Sides (R H : Finset V) (T : Finset (V × V)) (h : V × V → V) : Prop where
  disj : Disjoint R H
  row : ∀ e ∈ T, e.1 ∈ R
  head : ∀ e ∈ T, h e ∈ H
  middle : ∀ e ∈ T, e.2 ∉ R ∪ H

variable {R H : Finset V} {T : Finset (V × V)} {h : V × V → V}

def project (h : V × V → V) (e : V × V) : Sym2 V := s(e.1,h e)

def physical (h : V × V → V) (e : V × V) : Ed V := {s(e.1,e.2), s(h e,e.2)}

theorem physical_ledger (T : Finset (V × V)) (h : V × V → V) :
    T.biUnion (physical h) = arcEdges T ∪ extensions T h := by
  have eqn (e : V × V) : physical h e = {s(e.1,e.2)} ∪ {s(e.2,h e)} := by
    rw [Sym2.eq_swap (a := e.2) (b := h e)]; simp [physical]
  rw [funext eqn,biUnion_union,biUnion_singleton,biUnion_singleton]
  rfl

/-- Equality of projected edges cannot swap their sides. -/
theorem project_injective (sides : Sides R H T h)
    (hu : ∀ e ∈ T, ∀ a ∈ T, e.1 = a.1 → h e = h a → e = a) :
    Set.InjOn (project h) T := by
  intro e he a ha eqn
  rcases Sym2.eq_iff.mp eqn with ⟨hr,hh⟩ | ⟨hr,_⟩
  · exact hu e he a ha hr hh
  · exact (Finset.disjoint_left.mp sides.disj (sides.row e he) (hr ▸ sides.head a ha)).elim

/-- Invert the projection on its image to recover the requested middle. The
fallback is immaterial and also works on an empty vertex type. -/
theorem middle_function (hp : Set.InjOn (project h) T) :
    ∃ m : Sym2 V → V, ∀ e ∈ T, m (project h e) = e.2 := by
  classical
  refine ⟨fun d => if hd : ∃ e ∈ T, project h e = d then hd.choose.2 else d.out.1,?_⟩
  intro e he
  have hd : ∃ a ∈ T, project h a = project h e := ⟨e,he,rfl⟩
  simp only [dif_pos hd]
  exact congrArg Prod.snd (hp hd.choose_spec.1 he hd.choose_spec.2)

theorem project_between (sides : Sides R H T h) : Between (T.image (project h)) R H := by
  intro x y hxy
  obtain ⟨e,he,eqn⟩ := mem_image.mp hxy
  rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨sides.row e he,sides.head e he⟩
  · exact .inr ⟨sides.row e he,sides.head e he⟩

theorem project_degree [Fintype V] (sides : Sides R H T h) (v : V) (hv : v ∈ R) :
    (nbr (T.image (project h)) v).card ≤ (T.filter (fun e => e.1 = v)).card := by
  apply le_trans _ (card_image_le (s := T.filter (fun e => e.1 = v)) (f := h))
  apply card_le_card
  intro y hy
  obtain ⟨e,he,eqn⟩ := mem_image.mp (IncTools.mem_nbr.mp hy)
  rcases Sym2.eq_iff.mp eqn with ⟨hr,rfl⟩ | ⟨_,hh⟩
  · exact mem_image_of_mem h (mem_filter.mpr ⟨he,hr⟩)
  · exact (Finset.disjoint_left.mp sides.disj hv (hh ▸ sides.head e he)).elim

/-- Physical edges identify their occurrence globally, not just within a colour.
On an extension edge this uses uniqueness of the head at a fixed middle. -/
theorem physical_unique (sides : Sides R H T h)
    (hu : ∀ e ∈ T, ∀ a ∈ T, e.2 = a.2 → h e = h a → e = a)
    {e a : V × V} (he : e ∈ T) (ha : a ∈ T) {d : Sym2 V}
    (hd : d ∈ physical h e) (hd' : d ∈ physical h a) : e = a := by
  have agree {x y : V} (hx : x ∈ R ∪ H) (eqn : s(x,e.2) = s(y,a.2)) :
      x = y ∧ e.2 = a.2 :=
    (Sym2.eq_iff.mp eqn).resolve_right (fun hs => sides.middle a ha (hs.1 ▸ hx))
  have hr : e.1 ∈ R ∪ H := mem_union_left _ (sides.row e he)
  have hh : h e ∈ R ∪ H := mem_union_right _ (sides.head e he)
  simp only [physical,mem_insert,mem_singleton] at hd hd'
  rcases hd with rfl | rfl <;> rcases hd' with eqn | eqn
  · exact Prod.ext (agree hr eqn).1 (agree hr eqn).2
  · exact (Finset.disjoint_left.mp sides.disj (sides.row e he) ((agree hr eqn).1 ▸ sides.head a ha)).elim
  · exact (Finset.disjoint_left.mp sides.disj (sides.row a ha) ((agree hh eqn).1 ▸ sides.head e he)).elim
  · exact hu e he a ha (agree hh eqn).2 (agree hh eqn).1

end EG.Bands.Routing
