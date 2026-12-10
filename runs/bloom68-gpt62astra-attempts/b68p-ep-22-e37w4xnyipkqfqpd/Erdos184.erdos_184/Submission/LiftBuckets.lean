import Submission.LiftProjection
import Submission.LiftFamily

/-! # Private representatives, order saving, and the parent's held-back edges -/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- A canonical representative, independent of the family containing the
bucket. No global inhabitant of `V` is required. -/
def rep (Q : Finset V) (h : Q.Nonempty) : V := h.choose

omit [DecidableEq V] in
theorem rep_mem {Q : Finset V} (h : Q.Nonempty) : rep Q h ∈ Q := h.choose_spec

def collapse (B : Finset (Finset V)) (x : V) : V := by
  classical exact if h : ∃ Q ∈ B, x ∈ Q then rep h.choose ⟨x,h.choose_spec.2⟩ else x

theorem collapse_of_mem {B : Finset (Finset V)} (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    {Q : Finset V} (hQ : Q ∈ B) {x : V} (hx : x ∈ Q) : collapse B x = rep Q ⟨x,hx⟩ := by
  classical
  have h : ∃ T ∈ B, x ∈ T := ⟨Q,hQ,hx⟩
  have he := hd.elim h.choose_spec.1 hQ (fun dis => disjoint_left.mp dis h.choose_spec.2 hx)
  simp [collapse,h,he]

theorem collapse_of_out {B : Finset (Finset V)} {x : V} (hx : x ∉ B.biUnion id) : collapse B x = x := by
  classical
  have h : ¬ ∃ Q ∈ B, x ∈ Q := fun hm => hx (mem_biUnion.mpr hm)
  simp [collapse,h]

@[simp] theorem collapse_empty : collapse (∅ : Finset (Finset V)) = id := by
  funext x; exact collapse_of_out (by simp)

theorem collapse_insert {B : Finset (Finset V)} {Q : Finset V} (h : Q.Nonempty) (hne : Q ∉ B)
    (hd : (↑(insert Q B) : Set (Finset V)).PairwiseDisjoint id) :
    collapse (insert Q B) = collapse B ∘ squash Q (rep Q h) := by
  classical
  have hb : (B : Set (Finset V)).PairwiseDisjoint id := hd.subset (by simp)
  have miss {x} (hx : x ∈ Q) : x ∉ B.biUnion id := by
    intro hm; obtain ⟨R,hR,hr⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem hR) (fun he => hne (he ▸ hR))) hx hr
  funext x; rw [Function.comp_apply]
  by_cases hq : x ∈ Q
  · rw [squash_mem hq, collapse_of_mem hd (mem_insert_self ..) hq,collapse_of_out (miss (rep_mem h))]
  · rw [squash_out hq]; by_cases hx : x ∈ B.biUnion id
    · obtain ⟨R,hR,hr⟩ := mem_biUnion.mp hx
      rw [collapse_of_mem hd (mem_insert_of_mem hR) hr,collapse_of_mem hb hR hr]
    · rw [collapse_of_out hx]; apply collapse_of_out; simpa [hq] using hx

theorem collapse_outside {B : Finset (Finset V)} {C : Finset V} (sub : ∀ Q ∈ B, Q ⊆ C)
    {x : V} (hx : x ∉ C) : collapse B x = x := by
  apply collapse_of_out; intro hm; obtain ⟨Q,hQ,h⟩ := mem_biUnion.mp hm; exact hx (sub Q hQ h)

theorem collapse_inside {B : Finset (Finset V)} {C : Finset V} (sub : ∀ Q ∈ B, Q ⊆ C)
    {x : V} (hx : x ∈ C) : collapse B x ∈ C := by
  classical
  unfold collapse; split
  next h => exact sub _ h.choose_spec.1 (rep_mem _)
  next => exact hx

/-- The exact order of the quotient, including isolated vertices. -/
theorem order_eq (S : Finset V) (B : Finset (Finset V)) (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    (hs : ∀ Q ∈ B, Q ⊆ S) (hne : ∀ Q ∈ B, Q.Nonempty) :
    (S.image (collapse B)).card = S.card - (B.biUnion id).card + B.card := by
  classical
  let U := B.biUnion id
  let rep' (Q : B) := rep Q.val (hne _ Q.property)
  let T := B.attach.image rep'
  have inj : Function.Injective rep' := by
    intro Q R he; apply Subtype.ext
    have hQ : rep' Q ∈ Q.val := rep_mem _
    have hR : rep' R ∈ R.val := rep_mem _
    exact hd.elim Q.property R.property (fun d => disjoint_left.mp d hQ ((congrArg (· ∈ R.val) he).mpr hR))
  have hT : T.card = B.card := (card_image_of_injective _ inj).trans card_attach
  have ts : T ⊆ U := by
    intro x hx; obtain ⟨Q,_,rfl⟩ := mem_image.mp hx; exact mem_biUnion.mpr ⟨_,Q.property,rep_mem _⟩
  have union_eq : S.image (collapse B) = (S \ U) ∪ T := by
    ext x; constructor
    · intro hx; obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      by_cases hu : z ∈ U
      · obtain ⟨Q,hQ,hzQ⟩ := mem_biUnion.mp hu
        rw [collapse_of_mem hd hQ hzQ]; exact mem_union_right _ (mem_image_of_mem rep' (mem_attach _ ⟨Q,hQ⟩))
      · rw [collapse_of_out hu]; exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hu⟩)
    · intro hx; rcases mem_union.mp hx with h | h
      · exact mem_image.mpr ⟨_,(mem_sdiff.mp h).1,collapse_of_out (mem_sdiff.mp h).2⟩
      · obtain ⟨Q,_,rfl⟩ := mem_image.mp h; have q := rep_mem (hne _ Q.property)
        exact mem_image.mpr ⟨_,hs _ Q.property q,collapse_of_mem hd Q.property q⟩
  rw [union_eq,card_union_of_disjoint (sdiff_disjoint.mono_right ts),hT,card_sdiff_of_subset]
  exact biUnion_subset.mpr hs

/-- Internal `C` and `C`--`Y`, but *not* edges with both ends in `Y`. -/
def held (E : Edges V) (C Y : Finset V) : Edges V := by
  classical exact E.filter fun e => (∃ x ∈ e, x ∈ C) ∧ Internal (C ∪ Y) e

theorem mem_held {E : Edges V} {C Y : Finset V} {e : Sym2 V} :
    e ∈ held E C Y ↔ e ∈ E ∧ (∃ x ∈ e, x ∈ C) ∧ Internal (C ∪ Y) e := by classical exact mem_filter

theorem held_sub {E : Edges V} {C Y : Finset V} : held E C Y ⊆ E := fun _ he => (mem_held.mp he).1

theorem internal_held {E : Edges V} {C Y : Finset V} {e : Sym2 V} (he : e ∈ E) (h : Internal C e) : e ∈ held E C Y := by
  induction e using Sym2.ind with | _ x y =>
  exact mem_held.mpr ⟨he,⟨x,Sym2.mem_mk_left ..,(internal_mk.mp h).1⟩,h.mono subset_union_left⟩

theorem complement_no_inner {E : Edges V} {C Y : Finset V} {e : Sym2 V} (he : e ∈ E \ held E C Y) : ¬ Internal C e :=
  fun hi => (mem_sdiff.mp he).2 (internal_held (mem_sdiff.mp he).1 hi)

theorem incident_bound {E R : Edges V} {S C Y : Finset V} (hon : On E S) (hR : R ⊆ E \ held E C Y)
    {x : V} (hx : x ∈ C) : (incident R x).card ≤ (nb E (S \ (C ∪ Y)) x).card := by
  apply (card_le_card _).trans (card_image_le (f := Sym2.mk x) (s := nb E (S \ (C ∪ Y)) x))
  intro e he; obtain ⟨hr,hm⟩ := mem_filter.mp he; obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hm
  obtain ⟨he,hout⟩ := mem_sdiff.mp (hR hr)
  refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hon x y he).2.1,?_⟩,he⟩,rfl⟩
  exact fun hy => hout (mem_held.mpr ⟨he,⟨x,Sym2.mem_mk_left ..,hx⟩,internal_mk.mpr ⟨mem_union_left _ hx,hy⟩⟩)

theorem on_project {E : Edges V} {S C : Finset V} {B : Finset (Finset V)} (hon : On E S)
    (noInner : ∀ e ∈ E, ¬ Internal C e) (sub : ∀ Q ∈ B, Q ⊆ C) :
    On (project (collapse B) E) (S.image (collapse B)) := by
  intro u v huv; obtain ⟨e,he,heq⟩ := mem_image.mp huv
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨hx,hy,hne⟩ := hon x y he
  have unequal : collapse B x ≠ collapse B y := by
    by_cases xc : x ∈ C <;> by_cases yc : y ∈ C
    · exact False.elim (noInner _ he (internal_mk.mpr ⟨xc,yc⟩))
    · rw [collapse_outside sub yc]; exact fun h => yc (h ▸ collapse_inside sub xc)
    · rw [collapse_outside sub xc]; exact fun h => xc (h ▸ collapse_inside sub yc)
    · simpa [collapse_outside sub xc,collapse_outside sub yc] using hne
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,unequal⟩
  · exact ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hx,unequal.symm⟩
end
end EG.Lift
