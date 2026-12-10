import Submission.PrepTurns

/-! Lift `u < v` to the lower port at `u` and the upper port at `v`.
The orders used at these two kinds of ports are opposite. -/

namespace EG.Prep
open Function Finset SimpleGraph
variable {V : Type*} [Fintype V]

private theorem pair_inside {G : SimpleGraph V} {U : Finset V} {x y : V} :
    s(x,y) ∈ inside G U ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U := by
  classical
  simp [inside, Sym2.mem_iff]

variable [LinearOrder V]

/-- Each edge has a unique lift with its smaller endpoint first. -/
abbrev LiftEdge (G : SimpleGraph V) (U : Finset V) :=
  {p : V × V // p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 < p.2 ∧ G.Adj p.1 p.2}

open scoped Classical in
private theorem image_lifts (G : SimpleGraph V) (U : Finset V) :
    univ.image (fun i : LiftEdge G U => s(i.val.1, i.val.2)) = inside G U := by
  classical
  ext e
  constructor
  · intro he; obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact pair_inside.mpr ⟨i.2.2.2.2, i.2.1, i.2.2.1⟩
  · induction e using Sym2.ind with | _ x y =>
      intro he; obtain ⟨hxy, hx, hy⟩ := pair_inside.mp he
      rcases lt_or_gt_of_ne hxy.ne with h | h
      · exact mem_image.mpr ⟨⟨(x,y), hx, hy, h, hxy⟩, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨⟨(y,x), hy, hx, h, hxy.symm⟩, mem_univ _, Sym2.eq_swap⟩

open scoped Classical in
/-- All the nonmissing turns of the lifted routing shrink the projected edge interval. -/
theorem lift_routing (G : SimpleGraph V) (U : Finset V) : Nonempty (Routing G U (LiftEdge G U)) := by
  classical
  let I := LiftEdge G U
  let lo (i : I) := i.val.1
  let hi (i : I) := i.val.2
  have extI (i j : I) (hl : lo i = lo j) (hh : hi i = hi j) : i = j := Subtype.ext (Prod.ext hl hh)
  have ltI (i : I) : lo i < hi i := i.2.2.2.1
  obtain ⟨L, siteL, ordL⟩ := Ports.exists_sorted lo (fun i => OrderDual.toDual (hi i)) extI
  obtain ⟨R, siteR, ordR⟩ := Ports.exists_sorted hi lo (fun i j h l => extI i j l h)
  obtain ⟨c, hL, hR⟩ := balanced_orientation L R
  let P (s : Bool) := if s then R else L
  have hb (s : Bool) : (P s).Balanced c := by cases s <;> assumption
  let base (i : I) : G.Dart := ⟨(lo i, hi i), i.2.2.2.2⟩
  let d (i : I) := if c i then (base i).symm else base i
  have df (i) : (d i).fst = if c i then hi i else lo i := by cases h : c i <;> simp [d, base, h]
  have ds (i) : (d i).snd = if c i then lo i else hi i := by cases h : c i <;> simp [d, base, h]
  have de (i) : (d i).edge = s(lo i, hi i) := by cases h : c i <;> simp [d, base, h]
  have df' (i) : (d i).fst = (P (c i)).site i := by
    rw [df]; cases c i <;> first | exact (siteL i).symm | exact (siteR i).symm
  have ds' (i) : (d i).snd = (P (!(c i))).site i := by
    rw [ds]; cases c i <;> first | exact (siteL i).symm | exact (siteR i).symm
  let box (i : I) := U.filter fun v => lo i ≤ v ∧ v ≤ hi i
  have blo (i : I) : lo i ∈ box i := mem_filter.mpr ⟨i.2.1, le_rfl, (ltI i).le⟩
  have bhi (i : I) : hi i ∈ box i := mem_filter.mpr ⟨i.2.2.1, (ltI i).le, le_rfl⟩
  refine ⟨{ d := d, inj := ?_, cover := ?_, step := Follow P c, next_unique := Follow.next_unique hb,
            prev_unique := Follow.prev_unique hb, link := ?_, box := box, inU := fun i => filter_subset _ _,
            fst_mem := ?_, snd_mem := ?_, nest := ?_, start_bound := ?_, stop_bound := ?_ }⟩
  · intro i j h
    change (d i).edge = (d j).edge at h
    rw [de, de] at h
    rcases Sym2.eq_iff.mp h with h | ⟨h, h'⟩
    · exact extI i j h.1 h.2
    · have hh := ltI i; rw [h, h'] at hh; exact False.elim (hh.not_gt (ltI j))
  · simp_rw [de]; convert! image_lifts G U
  · intro i j h; rw [ds', df', ← h.1]; exact h.2.1
  · intro i; rw [df]; split <;> first | exact blo i | exact bhi i
  · intro i; rw [ds]; split <;> first | exact blo i | exact bhi i
  · intro i j h
    cases hc : c i with
    | false =>
      have hc' : c j = true := by rw [h.1, hc]; rfl
      have ht : R.Turn i j := by simpa only [hc', P, ↓reduceIte] using h.2
      have he := (siteR i).symm.trans (ht.1.trans (siteR j))
      have hl := ordR i j he ht.lt
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hu, h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hu, hl.le.trans h1, he ▸ h2⟩
      · rw [df, hc, if_neg (by decide : ¬ false = true)]
        intro hm; exact hl.not_ge (mem_filter.mp hm).2.1
    | true =>
      have hc' : c j = false := by rw [h.1, hc]; rfl
      have ht : L.Turn i j := by simpa only [hc', P, Bool.false_eq_true, ↓reduceIte] using h.2
      have he := (siteL i).symm.trans (ht.1.trans (siteL j))
      have hl : hi j < hi i := ordL i j he ht.lt
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hu, h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hu, he ▸ h1, h2.trans hl.le⟩
      · rw [df, hc, if_pos rfl]
        intro hm; exact hl.not_ge (mem_filter.mp hm).2.2
  · intro v; simp_rw [df']; convert! Follow.start_bound hb v
  · intro v; simp_rw [ds']; convert! Follow.stop_bound hb v

end EG.Prep
