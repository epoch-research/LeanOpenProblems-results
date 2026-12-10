import Submission.PathSlots

/-! Route each input to the output of the next nearer block, without wrapping.
Only the farthest output, nearest input, and possible odd leftover can be terminals. -/
namespace EG184.PathProof
noncomputable section
open Finset BipProof
open scoped Classical

variable {E : Edges}

/-- A decreasing transition of oriented edges. -/
def Turn (C : Coloring E) (a z : Dart) : Prop := z.1 = a.2 ∧
  ∃ b k, Slot C a.2 b (k+1) false a.1 ∧ Slot C a.2 b k true z.2

lemma Turn.next {C : Coloring E} {a d e : Dart} (h : Turn C a d) (g : Turn C a e) : d = e := by
  obtain ⟨hd,b,k,hi,ho⟩ := h
  obtain ⟨he,b',k',hi',ho'⟩ := g
  obtain ⟨rfl,hk⟩ := hi.indices hi'
  obtain rfl : k = k' := by omega
  exact Prod.ext (hd.trans he.symm) (ho.unique ho')

lemma Turn.prev {C : Coloring E} {a d e : Dart} (h : Turn C d a) (g : Turn C e a) : d = e := by
  obtain ⟨hd,b,k,hi,ho⟩ := h
  obtain ⟨he,b',k',hi',ho'⟩ := g
  have hv := hd.symm.trans he
  rw [hv] at hi ho
  obtain ⟨rfl,rfl⟩ := ho.indices ho'
  exact Prod.ext (hi.unique hi') hv

lemma Turn.inside {C : Coloring E} {a z : Dart} {V : Finset ℕ} (hOn : On E V) (h : Turn C a z) :
    Inside a.1 a.2 z.2 := by
  obtain ⟨_,b,k,hi,ho⟩ := h
  apply inside_of_gap (hOn _ _ ho.edge).2.2 (hi.half.trans ho.half.symm)
  by_contra! hle
  have hidx : idx (full E a.2 b) (gap a.2 a.1) ≤ idx (full E a.2 b) (gap a.2 z.2) := by
    rcases hle.lt_or_eq with h|h
    · exact (idx_strict hi.mem ho.mem h).le
    · rw [h]
  have h₁ := hi.index; have h₂ := ho.index; unfold block at h₁ h₂; omega

def spare (E : Edges) (v : ℕ) (b : Bool) := endpoint v b (atIdx (lengths E v b) 0)

def halfPins (C : Coloring E) (v : ℕ) (b : Bool) : Finset ℕ :=
  {spare E v b, rep C v b (num E v b - 1) true, rep C v b 0 false}

def pins (C : Coloring E) (v : ℕ) := halfPins C v false ∪ halfPins C v true

lemma half_sub (C : Coloring E) (v : ℕ) (b : Bool) : halfPins C v b ⊆ pins C v := by
  cases b
  · exact subset_union_left
  · exact subset_union_right

lemma pins_bound (C : Coloring E) (v : ℕ) : (pins C v).card ≤ 6 := by
  have aux (b) : (halfPins C v b).card ≤ 3 := by
    unfold halfPins
    calc
      _ ≤ _ := card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (card_insert_le ..) 1
      _ = 3 := by simp
  exact (card_union_le ..).trans (Nat.add_le_add (aux false) (aux true))

lemma spare_eq {v w : ℕ} (he : s(v,w) ∈ E) (hp : ¬paired E v w) :
    w = spare E v (side v w) := by
  have hl := trim_miss (mem_lengths he) hp
  rw [spare,← hl,endpoint_gap]

lemma pin_of_start (C : Coloring E) {v w : ℕ} (he : s(v,w) ∈ E) (hc : C.color (v,w) = true)
    (hn : ¬∃ d, Turn C d (v,w)) : w ∈ pins C v := by
  let b := side v w
  apply half_sub C v b
  by_cases hp : paired E v w
  · let k := block (full E v b) (gap v w)
    have hw : Slot C v b k true w := ⟨he,rfl,hp,rfl,hc⟩
    have ht := hw.lt
    have hk : ¬ k+1 < num E v b := by
      intro hb; obtain ⟨x,hx⟩ := slot_exists C v b hb false
      exact hn ⟨(x,v),rfl,b,k,hx,hw⟩
    have hi : k = num E v b - 1 := by omega
    have hh := hw.eq_rep; rw [hi] at hh; simp [halfPins,hh]
  · exact mem_insert.mpr (Or.inl (spare_eq he hp))

lemma pin_of_stop (C : Coloring E) {v w : ℕ} (he : s(v,w) ∈ E) (hc : C.color (v,w) = false)
    (hn : ¬∃ d, Turn C (w,v) d) : w ∈ pins C v := by
  let b := side v w
  apply half_sub C v b
  by_cases hp : paired E v w
  · let k := block (full E v b) (gap v w)
    have hw : Slot C v b k false w := ⟨he,rfl,hp,rfl,hc⟩
    have ht := hw.lt
    have hi : k = 0 := by
      by_contra h
      obtain ⟨x,hx⟩ := slot_exists C v b (show k-1 < num E v b by omega) true
      exact hn ⟨(v,x),rfl,b,k-1,by rwa [show k-1+1 = k by omega],hx⟩
    have hh := hw.eq_rep; rw [hi] at hh; simp [halfPins,hh]
  · exact mem_insert.mpr (Or.inl (spare_eq he hp))

lemma routing (E : Edges) (V : Finset ℕ) (hOn : On E V) : Nonempty (Routing E) := by
  obtain ⟨C⟩ := coloring E V hOn
  let D := (V.product V).filter (fun d => unordered d ∈ E ∧ C.color d = true)
  have hd (v w : ℕ) : (v,w) ∈ D ↔ s(v,w) ∈ E ∧ C.color (v,w) = true := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_product.mpr ⟨(hOn _ _ h.1).1,(hOn _ _ h.1).2.1⟩
  have hb {v w : ℕ} (he : s(v,w) ∈ E) : C.color (v,w) = false ↔ (w,v) ∈ D := by
    rw [hd,C.rev v w he]; have he' : s(w,v) ∈ E := Sym2.eq_swap ▸ he
    simp [he']
  refine ⟨⟨D,?_,?_,Turn C,?_,Turn.next,Turn.prev,fun h => h.1,Turn.inside hOn,
    pins C,pins_bound C,?_,?_⟩⟩
  · ext e
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨⟨v,w⟩,ha,rfl⟩ := mem_image.mp h; exact ((hd _ _).mp ha).1
    · induction e using Sym2.inductionOn with | _ v w =>
      cases hh : C.color (v,w) with
      | true => exact mem_image.mpr ⟨(v,w),(hd _ _).mpr ⟨h,hh⟩,rfl⟩
      | false => exact mem_image.mpr ⟨(w,v),(hb h).mp hh,Sym2.eq_swap⟩
  · rintro ⟨v,w⟩ ha z hz eq
    rcases Sym2.mk_eq_mk_iff.mp eq with he|he
    · exact he
    · have he' : z = (w,v) := congrArg Prod.swap he.symm
      subst z
      obtain ⟨hv,hh⟩ := (hd _ _).mp ha
      have bad := (hb hv).mpr hz; rw [hh] at bad; contradiction
  · intro a z h
    obtain ⟨hv,b,k,hi,ho⟩ := h
    exact ⟨(hb hi.edge).mp hi.dir,by
      have hm := (hd _ _).mpr ⟨ho.edge,ho.dir⟩; rwa [← hv] at hm⟩
  · rintro ⟨v,w⟩ ha hn; exact pin_of_start C ((hd _ _).mp ha).1 ((hd _ _).mp ha).2 hn
  · rintro ⟨w,v⟩ ha hn
    have he : s(v,w) ∈ E := Sym2.eq_swap ▸ ((hd _ _).mp ha).1
    exact pin_of_stop C he ((hb he).mpr ha) hn

end
end EG184.PathProof
