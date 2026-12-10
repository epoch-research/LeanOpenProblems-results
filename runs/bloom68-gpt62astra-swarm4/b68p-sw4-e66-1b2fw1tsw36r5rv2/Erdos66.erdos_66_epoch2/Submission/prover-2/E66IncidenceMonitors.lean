import Submission.E66IncidenceComponents

namespace E66Incidence
open E66Layout

/-- Rank in the old *physical upper* interval, not the lower domain order or the sort order. -/
def rank (L : Layout) (e : Link) := (L.links.filter (fun l => l.y < e.y)).card
def firstLinks (L : Layout) (r : ℕ) := L.links.filter (fun e => rank L e < r)

def Early (L M : Layout) (r : ℕ) := ∀ e ∈ firstLinks L r, e.ys.stop ≤ M.half

theorem early_above {L M : Layout} (h : L.Regular) (sep : 2*L.half ≤ M.half) (r : ℕ) : Early L M r := by
  intro e he; exact ((h.ypos.1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1)).2.2).trans sep

private theorem yseparate {L : Layout} (h : L.Regular) {e f : Link} (he : e ∈ L.links) (hf : f ∈ L.links)
    (hy : e.y < f.y) : e.ys.stop ≤ f.y := by
  have me : e.ys ∈ L.yslots := Finset.mem_image_of_mem _ he
  have mf : f.ys ∈ L.yslots := Finset.mem_image_of_mem _ hf
  have ⟨pos,lo,stop⟩ := h.ypos.1 _ mf
  have hr := h.y_range hf
  obtain ⟨z,_,uniq⟩ := h.ypos.2 f.y hr.1 hr.2
  by_contra! cross
  have ez := uniq _ ⟨me,hy.le,cross⟩
  have fz := uniq _ ⟨mf,le_rfl,by change f.y < f.y+f.bits; exact Nat.lt_add_of_pos_right pos⟩
  exact hy.ne (congrArg Slot.start (ez.trans fz.symm))

namespace Overlay
variable {L M : Layout} {w : ℕ} (D : Overlay L M w)

theorem hole_count : Fintype.card D.Hole = min D.a (D.b-D.a) := by
  rw [Fintype.card_fin]; change min _ _ - _ = _; omega

/-- The amount of promotable old grid in the new low half is exact, capped by the old half. -/
theorem enough_iff {r : ℕ} (hw : 0 < w) : r ≤ Fintype.card D.Hole ↔
    r ≤ D.a ∧ L.half+r*w ≤ M.half := by
  have := D.nested
  rw [D.hole_count,D.oldHalf,D.newHalf,← Nat.add_mul,mul_le_mul_iff_left₀ hw]; omega

theorem first_at (j : ℕ) (hj : j<D.a) : ∃ e ∈ L.links, e.y = (D.a+j)*w := by
  let y := D.a+j
  have yl : D.a ≤ y := by dsimp [y]; omega
  have yu : y < 2*D.a := by dsimp [y]; omega
  have hm := D.old (D.p.x y) (D.p.xr y yl yu)
  rw [D.p.yx y yl yu] at hm
  rcases hm with H | ⟨s,hs,H⟩
  · exact ⟨_,H,rfl⟩
  · refine ⟨_,H 0 (by decide),?_⟩; change (2*y+0)*s=y*w; rw [hs]; ring

theorem protected_lt {r : ℕ} (hw : 0 < w) (hr : r ≤ D.a) {e : Link} (he : e ∈ firstLinks L r) :
    e.y < (D.a+r)*w := by
  have f (i : Fin r) := D.first_at i.val (i.isLt.trans_le hr)
  by_contra! hy
  let S := L.links.filter fun l => l.y < e.y
  let g (i : Fin r) : S := ⟨(f i).choose,Finset.mem_filter.mpr ⟨(f i).choose_spec.1,
    (f i).choose_spec.2.symm ▸ (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left i.isLt D.a) hw).trans_le hy⟩⟩
  have inj : Function.Injective g := by
    intro i j eq
    have h := congrArg (fun z : S => z.val.y) eq
    change (f i).choose.y = (f j).choose.y at h
    rw [(f i).choose_spec.2,(f j).choose_spec.2] at h
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hw h))
  have n : r ≤ S.card := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  exact (Finset.mem_filter.mp he).2.not_ge n

theorem early_of_units {r : ℕ} (hw : 0 < w) (reg : L.Regular) (hr : r ≤ Fintype.card D.Hole) : Early L M r := by
  have ⟨le,hl⟩ := (D.enough_iff hw).mp hr
  intro e he
  have mem := (Finset.mem_filter.mp he).1
  rw [D.oldHalf,← Nat.add_mul] at hl
  apply le_trans _ hl
  rcases le.lt_or_eq with lt | rfl
  · obtain ⟨f,hf,eq⟩ := D.first_at r lt
    rw [← eq]; exact yseparate reg mem hf (eq ▸ D.protected_lt hw le he)
  · have hm := (reg.ypos.1 _ (Finset.mem_image_of_mem _ mem)).2.2
    simpa only [D.oldHalf,two_mul,Nat.add_mul] using hm

/-- Exact membership below the old/new boundary in the index format used for cuts. -/
def unitLinks (i : D.Hole) := L.links.filter (fun e => e.y/w = (D.holeY i).val)

theorem disjoint_holes {i j : D.Hole} (hn : i ≠ j) : Disjoint (D.unitLinks i) (D.unitLinks j) := by
  apply Finset.disjoint_left.mpr; intro e hi hj
  have eq := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
  exact hn (Fin.ext (Nat.add_left_cancel eq))

theorem protected_on_path {r : ℕ} (hw : 0<w) (reg : L.Regular) (hr : r ≤ Fintype.card D.Hole)
    {e : Link} (he : e ∈ firstLinks L r) : ∃ i : D.Hole, i.val < r ∧ e ∈ D.unitLinks i := by
  have mem := (Finset.mem_filter.mp he).1
  have hy := D.protected_lt hw ((D.enough_iff hw).mp hr).1 he
  have lo := (reg.y_range mem).1
  rw [D.oldHalf] at lo
  have a := (Nat.le_div_iff_mul_le hw).mpr lo
  have b := (Nat.div_lt_iff_lt_mul hw).mpr hy
  rw [Fintype.card_fin] at hr
  exact ⟨⟨e.y/w-D.a,by omega⟩,by change e.y/w-D.a<r; omega,Finset.mem_filter.mpr ⟨mem,by change _=D.a+(e.y/w-D.a); omega⟩⟩
end Overlay
end E66Incidence

namespace E66Incidence
open E66Layout
private theorem eq_of_contains {L : Layout} (reg : L.Regular) {e f : Link} (he : e ∈ L.links) (hf : f ∈ L.links)
    (h : f.ys.contains e.y) : e=f := by
  have hr := reg.y_range he
  obtain ⟨z,_,uniq⟩ := reg.ypos.2 e.y hr.1 hr.2
  have me : e.ys ∈ L.yslots := Finset.mem_image_of_mem _ he
  have hp := (reg.ypos.1 _ me).1
  apply reg.ymono he hf
  exact (uniq _ ⟨me,le_rfl,Nat.lt_add_of_pos_right hp⟩).trans (uniq _ ⟨Finset.mem_image_of_mem _ hf,h⟩).symm

/-- An exact count of the ranked monitors even for nonuniform layouts. -/
theorem card_firstLinks {L : Layout} (reg : L.Regular) (r : ℕ) : (firstLinks L r).card = min r L.links.card := by
  have lt {e f : Link} (he : e ∈ L.links) (h : e.y < f.y) : rank L e < rank L f := by
    apply Finset.card_lt_card; apply (Finset.ssubset_iff_of_subset (fun _ hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2.trans h⟩)).mpr
    exact ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,by simp⟩
  have eq_of_y {e f : Link} (he : e ∈ L.links) (hf : f ∈ L.links) (hy : e.y=f.y) : e=f := by
    apply eq_of_contains reg he hf; rw [hy]
    have hp := (reg.ypos.1 _ (Finset.mem_image_of_mem _ hf)).1
    exact ⟨le_rfl,Nat.lt_add_of_pos_right hp⟩
  have le {e : Link} (h : e ∈ L.links) : rank L e < L.links.card := by
    apply Finset.card_lt_card; apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr; exact ⟨e,h,by simp⟩
  let f (e : L.links) : Fin L.links.card := ⟨rank L e.val,le e.property⟩
  have inj : Function.Injective f := by
    intro x y eq; have h : rank L x.val = rank L y.val := congrArg Fin.val eq
    apply Subtype.ext; apply eq_of_y x.2 y.2; rcases lt_trichotomy x.val.y y.val.y with hi | hi | hi
    · exact ((lt x.2 hi).ne h).elim
    · exact hi
    · exact ((lt y.2 hi).ne h.symm).elim
  have surj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp⟩).2
  let g (e : firstLinks L r) : Fin (min r L.links.card) :=
    ⟨rank L e.val,lt_min (Finset.mem_filter.mp e.property).2 (le (Finset.mem_filter.mp e.property).1)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e; apply Subtype.ext
      exact congrArg (fun z : L.links => z.val) (inj (a₁ := ⟨x.val,(Finset.mem_filter.mp x.2).1⟩)
        (a₂ := ⟨y.val,(Finset.mem_filter.mp y.2).1⟩) (Fin.ext (congrArg (fun z : Fin (min r L.links.card) => z.val) e)))
    · intro i; obtain ⟨e,he⟩ := surj ⟨i.val,i.isLt.trans_le (min_le_right ..)⟩
      have hh : rank L e.val=i.val := congrArg Fin.val he
      exact ⟨⟨e.val,Finset.mem_filter.mpr ⟨e.2,hh ▸ i.isLt.trans_le (min_le_left ..)⟩⟩,Fin.ext hh⟩
  simpa using Fintype.card_congr (Equiv.ofBijective g bij)

namespace Overlay
variable {L M : Layout} {w : ℕ} (D : Overlay L M w)

/-- Exactly the one or two old **physical** monitors at the hole of this path. -/
theorem unitLinks_eq (hw : 0<w) (reg : L.Regular) (i : D.Hole) :
    let x := (D.holeX i).val; let y := (D.holeY i).val
    D.unitLinks i = {atom w x y} ∨ ∃ h, w=2*h ∧
      D.unitLinks i = {atom h (2*x) (2*y), atom h (2*x+1) (2*y+1)} := by
  let x := (D.holeX i).val; let y := (D.holeY i).val
  have H := D.old x (D.holeX_lo i); rw [show D.p.y x=y from D.holeXY i] at H
  have run {e : Link} (he : e ∈ D.unitLinks i) : e ∈ L.links ∧ y*w ≤ e.y ∧ e.y < y*w+w := by
    have ⟨mem,eq⟩ := Finset.mem_filter.mp he
    have hi := (Nat.div_lt_iff_lt_mul hw).mp (show e.y/w < y+1 by change e.y/w=y at eq; omega)
    exact ⟨mem,(Nat.le_div_iff_mul_le hw).mp eq.ge,by rwa [Nat.succ_mul] at hi⟩
  rcases H with h | ⟨s,hs,h⟩
  · left; ext e; rw [Finset.mem_singleton]; constructor
    · intro he; obtain ⟨hm,h1,h2⟩ := run he; exact eq_of_contains reg hm h ⟨h1,h2⟩
    · rintro rfl; exact Finset.mem_filter.mpr ⟨h,Nat.mul_div_cancel _ hw⟩
  · refine .inr ⟨s,hs,?_⟩; have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
    have h1 := h 1 (by decide)
    have eq : 2*y*s=y*w := by rw [hs]; ring
    have eq' : (2*y+1)*s=y*w+s := by rw [hs]; ring
    ext e; rw [Finset.mem_insert,Finset.mem_singleton]; constructor
    · intro he; obtain ⟨mem,lo,hi⟩ := run he
      by_cases before : e.y<y*w+s
      · left; apply eq_of_contains reg mem h0; change 2*y*s ≤ e.y ∧ e.y<2*y*s+s; rw [eq]; exact ⟨lo,before⟩
      · right; apply eq_of_contains reg mem h1; change (2*y+1)*s ≤ e.y ∧ e.y<(2*y+1)*s+s; rw [eq']; omega
    · rintro (rfl|rfl)
      · exact Finset.mem_filter.mpr ⟨h0,show 2*y*s/w=y by rw [eq,Nat.mul_div_cancel _ hw]⟩
      · refine Finset.mem_filter.mpr ⟨h1,?_⟩; change (2*y+1)*s/w=y
        rw [eq',Nat.mul_comm y w,Nat.mul_add_div hw,Nat.div_eq_of_lt (by omega : s<w),Nat.add_zero]

end Overlay
end E66Incidence
