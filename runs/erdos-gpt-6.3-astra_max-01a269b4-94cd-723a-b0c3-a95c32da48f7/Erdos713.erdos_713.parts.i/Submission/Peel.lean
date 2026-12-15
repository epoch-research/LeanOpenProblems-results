import Submission.Side

/-!
# The box pivot dichotomy

At a predictable transversal the excess from both subtracks and a whole
additional width can be charged, except possibly when peeling an outside
step. In that case the exterior position has to be independent from the
peeled label.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {i j : ℕ} {w : ℝ}

private lemma peel_algebra {X Y Z u v b c l a e : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hx : w+Y+Z-b-c ≤ X) (hu : u = Y-a) (hv : v = Z-e)
    (ht : X ≤ a+e+1) (hu' : 0 ≤ u) (hv' : v ≤ 1) (hb : b = 0 ∨ 1-w ≤ u-b)
    (hc : 1-w ≤ v-c) (h₀ : 0 < i → w ≤ u)
    (ha : i = 0 → a = 0) (hl : i = 0 → X ≤ l-1+e) (hl' : i = 0 → l ≤ 2) :
    i = 0 ∧ l = 2 ∧ Z ≤ X ∧ e+1 ≤ X := by
  have hu₀ : u-b ≤ 0 := by linarith
  have hb₀ : b = 0 := hb.resolve_right (by linarith)
  have hi : i = 0 := by by_contra h; linarith [h₀ (Nat.pos_of_ne_zero h)]
  specialize ha hi
  specialize hl hi
  specialize hl' hi
  refine ⟨hi,?_,?_,?_⟩ <;> linarith

private lemma peel_bound {A E : Finset V} {p q c : V} (D : IsDim d) (hc : d {c} = 1)
    (H : Track G d L M P r (i+1+j))
    (ha : A = r.front i) (he : E = (r.shift (i+1)).back j) (h : c = r.c i)
    (hp' : p = r.p i) (hq' : q = r.p (i+1)) :
    r.excess d (i+1+j) ≤ (d A - i - 1) + (d E - j - 1) + 1 ∧
    (i = 0 → r.excess d (i+1+j) ≤ P.l - 1 + (d E - j - 1)) ∧
    (j = 0 → r.excess d (i+1+j) ≤ (P.turn (i+1+j)).l - 1 + (d A - i - 1)) := by
  have ht : r.boundary (i+1+j) = insert c (A ∪ E) := by
    rw [ha,he,h,Route.boundary,Route.colors_add,Route.colors_add r i 1,Route.colors_one,
      Route.shift_c,Nat.add_zero,Route.front,Route.back,Route.shift_p]
    dnorm; rfl
  simp only [Route.excess,ht,Nat.cast_add,Nat.cast_one]
  refine ⟨by linarith only [D.add1 c (A ∪ E),D.sub A E,hc],?_,?_⟩
  · intro hi
    have eq : A = {p} := by rw [ha,hp',hi,Route.front,Route.colors_zero]; simp
    have hs : d {p,c} = P.l := by rw [hp',h,hi]; exact (H.step 0 (by omega)).dxc
    rw [eq,hi,Nat.cast_zero]
    dcalc [D.sub {p,c} E,hs]
  · intro hj
    have eq : E = {q} := by rw [he,hq',hj,Route.back,Route.colors_zero,Route.shift_p,Nat.add_zero]; simp
    have hs : d {q,c} = (P.turn (i+1+j)).l := by
      rw [hq',h,hj,Nat.add_zero,Profile.turn_succ]; exact (H.step i (by omega)).dyc
    rw [eq,hj,Nat.cast_zero] at *
    dcalc [D.sub {q,c} A,hs]

set_option maxHeartbeats 800000 in
theorem Track.box_excess (H : Track G d L M P r (i+1+j)) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (B : Balanced P w) (h : relD d (r.boundary (i+1+j)) {r.t i} = 0) :
    let s := r.shift (i+1)
    w + r.excess d i + s.excess d j ≤ r.excess d (i+1+j) ∨
    (i = 0 ∧ P.l = 2 ∧ s.excess d j ≤ r.excess d (i+1+j) ∧
      d (s.back j) - j ≤ r.excess d (i+1+j)) ∨
    (j = 0 ∧ (P.turn (i+1+j)).l = 2 ∧ r.excess d i ≤ r.excess d (i+1+j) ∧
      d (r.front i) - i ≤ r.excess d (i+1+j)) := by
  have D := R.toIsDim
  let s := r.shift (i+1)
  let A := r.front i
  let E := s.back j
  let u := relD d A {r.p i}
  let v := relD d E {r.p (i+1)}
  let b := relD d (insert (r.t i) A) {r.p i}
  let c := relD d (insert (r.t i) E) {r.p (i+1)}
  have S := H.step i (by omega)
  have hl := H.take D (show i ≤ i+1+j by omega)
  have hr := H.drop D
  have hlr := H.box_rel D B
  have hb : b = 0 ∨ 1-w ≤ u-b := by
    apply box_loss R (turned_zero hz i) (turned_ne hne i) (B.turn i) S
    refine le_antisymm ?_ ?_
    · have hh := D.more (C:={r.t i}) (show {r.p i} ⊆ insert (r.p i) A by dsub)
      dcalc [hh,S.dtx,S.dx,(B.turn i).m,(B.turn i).a,(B.turn i).p]
    · exact hlr.1.ge.trans (D.more (insert_subset (r.end_mem i) (r.left_sub i)) _)
  have hc : c = 0 ∨ 1-w ≤ v-c := by
    apply box_loss R (turned_zero (L:=M) (M:=L) (d:=d) (by dcalc [hz]) i)
      (turned_ne hne.symm i) (B.turn i).flip S.flip
    refine le_antisymm ?_ ?_
    · have hh := D.more (C:={r.t i}) (show {r.p (i+1)} ⊆ insert (r.p (i+1)) E by dsub)
      dcalc [hh,S.dty,S.dy,(B.turn i).m,(B.turn i).b,(B.turn i).q]
    · exact hlr.2.ge.trans (D.more (insert_subset (s.source_mem j) (s.right_sub j)) _)
  have hu : u = r.excess d i - (d A - i - 1) := by
    unfold u A Route.excess Route.front Route.boundary
    dnorm; ring
  have hv : v = s.excess d j - (d E - j - 1) := by
    change relD d E {s.p 0} = _
    unfold E Route.excess Route.back Route.boundary
    dnorm; ring
  have hx : w + r.excess d i + s.excess d j - b - c ≤ r.excess d (i+1+j) := by
    unfold b c E A s
    rw [H.excess_eq B,hl.excess_eq B,hr.excess_eq (B.turn (i+1)),Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have hp := Route.box_pivot D h
    dsimp only at hp
    linarith only [hp]
  have hp := H.point_one B (show i ≤ i+1+j by omega)
  have hq := H.point_one B (show i+1 ≤ i+1+j by omega)
  have ht := H.color_one B (show i < i+1+j by omega)
  obtain ⟨htot,hleft,hright⟩ := peel_bound (A:=A) (E:=E) D ht H rfl rfl rfl rfl rfl
  by_cases ec : c = 0
  · by_cases eb : b = 0
    · exact Or.inl (by rw [ec,eb,sub_zero,sub_zero] at hx; exact hx)
    right; right
    have l₂ : j = 0 → (P.turn (i+1+j)).l ≤ 2 := by
      intro hj
      rw [hj,Nat.add_zero,Profile.turn_succ]
      change (P.turn i).r ≤ 2
      linarith only [S.dyc,D.add1 (r.p (i+1)) {r.c i},hq,ht]
    have hu' : u ≤ 1 := (D.rel_bound A _).trans_eq hp
    have ha : j = 0 → d E - j - 1 = 0 := by
      intro hj
      unfold E s
      simp [Route.back,hj,hq]
    have hloss := hb.resolve_left eb
    obtain ⟨hj,h₂,h₃,h₄⟩ := peel_algebra (i:=j) (X:=r.excess d (i+1+j)) (c:=b) (b:=c)
      B.pos B.small (by linarith only [hx] : w + s.excess d j + r.excess d i - c - b ≤ _)
      hv hu (by linarith only [htot]) ((D.rel E).nn _) hu' hc hloss
      (fun h' => (hr.side_lower D (B.turn (i+1)) h').2) ha hright l₂
    exact ⟨hj,h₂,h₃,by linarith only [h₄]⟩
  right; left
  have hl₁ : i = 0 → P.l ≤ 2 := by
    intro e
    have ee : d {r.p i,r.c i} = P.l := by rw [S.dxc,e,Profile.turn_zero]
    linarith only [ee,hp,ht,D.add1 (r.p i) {r.c i}]
  have hv' : v ≤ 1 := (D.rel_bound E _).trans_eq hq
  have ha : i = 0 → d A - i - 1 = 0 := by
    intro hi
    unfold A
    simp [Route.front,hi,hl.start,B.p]
  have hloss := hc.resolve_left ec
  obtain ⟨hi,h₂,h₃,h₄⟩ := peel_algebra B.pos B.small hx hu hv htot ((D.rel A).nn _) hv' hb hloss
      (fun h' => (hl.side_lower D B h').1) ha hleft hl₁
  exact ⟨hi,h₂,h₃,by linarith only [h₄]⟩

end EP713
