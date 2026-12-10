import Mathlib

/-! One prescribed scale only. A mark is a label, not a new point, a tile visit, or an
unlabeled triple. `ClockChart` need only supply times at actual incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos104.LittleTiles
variable {E V : Type*}

abbrev Grid := ℕ × ℕ

def supp (w : E → Fin 3 → V) (e : E) : Finset V := univ.image (w e)

def participants (H : Finset E) (w : E → Fin 3 → V) : Finset V := H.biUnion (supp w)

@[simp] theorem mem_supp {w : E → Fin 3 → V} {e v} : v ∈ supp w e ↔ ∃ i, w e i = v := by
  simp [supp]

@[simp] theorem mem_participants {H : Finset E} {w : E → Fin 3 → V} {v} :
    v ∈ participants H w ↔ ∃ e ∈ H, ∃ i, w e i = v := by simp [participants]

/-- No assumption about the number of visits, the shape of a star, or a hereditary property. -/
structure ClockChart (H : Finset E) (P : Finset V) (w : E → Fin 3 → V) (n C : ℕ) where
  loc : E → Grid
  time : V → E → ℕ
  inj : Set.InjOn loc ↑H
  size : P.card ≤ n
  box : ∀ e ∈ H, (loc e).1 ≤ n ∧ (loc e).2 ≤ n
  within : ∀ e ∈ H, ∀ v ∈ supp w e, v ∈ P
  stop : ∀ e ∈ H, ∀ v ∈ supp w e, time v e ≤ C*n
  lip : ∀ e ∈ H, ∀ f ∈ H, ∀ v ∈ supp w e, v ∈ supp w f →
    Nat.dist (loc e).1 (loc f).1 ≤ Nat.dist (time v e) (time v f) ∧
    Nat.dist (loc e).2 (loc f).2 ≤ Nat.dist (time v e) (time v f)

/-- The only data returned to the height argument. Both caps concern this very same
subfamily of original marks, on the original slots. -/
structure Packet (H : Finset E) (w : E → Fin 3 → V) (r L D : ℕ) where
  marks : Finset E
  sub : marks ⊆ H
  sites_le : (participants marks w).card ≤ L*r
  marks_le : marks.card ≤ r^2
  mass : r^2 ≤ D*marks.card

lemma Packet.weaken {H T : Finset E} {w : E → Fin 3 → V} {r L D : ℕ}
    (p : Packet H w r L D) (h : H ⊆ T) : Nonempty (Packet T w r L D) :=
  ⟨{p with sub := p.sub.trans h}⟩

private def tile (r : ℕ) (p : Grid) : Grid := (p.1/r, p.2/r)
private def rems (r : ℕ) (p : Grid) : Grid := (p.1%r, p.2%r)
private def square (s : ℕ) : Finset Grid := range s ×ˢ range s
private lemma csq (s : ℕ) : (square s).card = s^2 := by simp [square, pow_two]

private lemma near {a b r : ℕ} (hr : 0 < r) (h : Nat.dist a b < r) (hp : a/r%2 = b/r%2) :
    a/r = b/r := by
  have h1 : a ≤ b+r := by unfold Nat.dist at h; omega
  have h2 : b ≤ a+r := by unfold Nat.dist at h; omega
  have h3 := Nat.div_le_div_right (c:=r) h1
  have h4 := Nat.div_le_div_right (c:=r) h2
  rw [Nat.add_div_right _ hr] at h3 h4
  omega

private lemma close_of_div {a b r : ℕ} (hr : 0 < r) (h : a/r = b/r) : Nat.dist a b < r := by
  have h1 := Nat.div_add_mod a r; rw [h] at h1
  have h2 := Nat.div_add_mod b r
  have h3 := Nat.mod_lt a hr; have h4 := Nat.mod_lt b hr
  unfold Nat.dist; omega

private lemma card_in_tile {H : Finset E} {loc : E → Grid} (hinj : Set.InjOn loc ↑H)
    {r : ℕ} (hr : 0 < r) (b : Grid) : (H.filter fun e => tile r (loc e) = b).card ≤ r^2 := by
  rw [←csq]
  apply card_le_card_of_injOn (fun e => rems r (loc e))
  · intro e _; exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr), mem_range.mpr (Nat.mod_lt _ hr)⟩
  · intro e he f hf h
    have h' := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    apply hinj (mem_filter.mp he).1 (mem_filter.mp hf).1
    apply Prod.ext
    · have hd := congrArg Prod.fst h'; have hm := congrArg Prod.fst h
      simp only [tile, rems] at hd hm
      have h1 := Nat.div_add_mod (loc e).1 r; rw [hd, hm] at h1
      exact h1.symm.trans (Nat.div_add_mod (loc f).1 r)
    · have hd := congrArg Prod.snd h'; have hm := congrArg Prod.snd h
      simp only [tile, rems] at hd hm
      have h1 := Nat.div_add_mod (loc e).2 r; rw [hd, hm] at h1
      exact h1.symm.trans (Nat.div_add_mod (loc f).2 r)

variable {H : Finset E} {P : Finset V} {w : E → Fin 3 → V} {n C r : ℕ}

private def visits (A : ClockChart H P w n C) (r : ℕ) (v : V) : Finset Grid :=
  (H.filter fun e => v ∈ supp w e).image fun e => tile r (A.loc e)

/-- Per-site load: pick one actual mark witnessing each visited tile. Its clock bin
and the two parities of the tile identify that tile among all the choices at this site. -/
private lemma visit_count (A : ClockChart H P w n C) (hr : 0 < r) (v : V) :
    (visits A r v).card ≤ (C*n/r+1)*4 := by
  have ex : ∀ b ∈ visits A r v, ∃ e ∈ H, v ∈ supp w e ∧ tile r (A.loc e) = b := by
    intro b hb; obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, rfl⟩
  choose repr hrH hrV heq using ex
  let target := range (C*n/r+1) ×ˢ square 2
  let code : (b : ↥(visits A r v)) → ↥target := fun b =>
    ⟨(A.time v (repr b b.2)/r, rems 2 b), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (A.stop _ (hrH b b.2) _ (hrV b b.2)))), mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩⟩
  have hi : Function.Injective code := by
    intro a b hab
    have h := congrArg Subtype.val hab
    have ht := congrArg Prod.fst h; have hp := congrArg Prod.snd h
    have hz := close_of_div hr ht
    obtain ⟨h1,h2⟩ := A.lip _ (hrH a a.2) _ (hrH b b.2) v (hrV a a.2) (hrV b b.2)
    apply Subtype.ext
    rw [← heq a a.2, ← heq b b.2]
    change rems 2 a.val = rems 2 b.val at hp
    rw [← heq a a.2, ← heq b b.2] at hp
    exact Prod.ext (near hr (h1.trans_lt hz) (congrArg Prod.fst hp))
      (near hr (h2.trans_lt hz) (congrArg Prod.snd hp))
  simpa [target, csq] using card_le_card_of_injective hi

/-- Actual marks of one rank tile, not visits counted with repetition. -/
def ClockChart.tileMarks (A : ClockChart H P w n C) (r : ℕ) (b : Grid) : Finset E :=
  H.filter fun e => tile r (A.loc e) = b

@[simp] theorem ClockChart.mem_tileMarks (A : ClockChart H P w n C) {r : ℕ} {b : Grid} {e : E} :
    e ∈ A.tileMarks r b ↔ e ∈ H ∧ ((A.loc e).1/r,(A.loc e).2/r) = b := mem_filter

/-- At least one literal tile is both dense in the input marks and lightly loaded. -/
theorem ClockChart.exists_tile (A : ClockChart H P w n C) {K : ℕ}
    (hd : n^2 ≤ K*H.card) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ b : Grid, b.1 ≤ n/r ∧ b.2 ≤ n/r ∧
      (participants (A.tileMarks r b) w).card ≤ 16*K*(C+1)*r ∧
      (A.tileMarks r b).card ≤ r^2 ∧ r^2 ≤ 16*K*(A.tileMarks r b).card := by
  let I := square (n/r+1)
  let key := fun e => tile r (A.loc e)
  let fiber := fun b => H.filter (fun e => key e = b)
  let users := fun b => P.filter (fun v => b ∈ visits A r v)
  have hI : ∀ e ∈ H, key e ∈ I := by
    intro e he
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (A.box e he).1)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (A.box e he).2))⟩
  have sm : ∑ b ∈ I, (fiber b).card = H.card := by
    simpa [fiber] using sum_fiberwise_of_maps_to hI (fun _ => (1 : ℕ))
  have total : ∑ b ∈ I, (users b).card ≤ P.card*((C*n/r+1)*4) := by
    simp only [users, card_filter, sum_comm (s:=I) (t:=P)]
    apply (sum_le_card_nsmul P _ ((C*n/r+1)*4) ?_).trans_eq (by simp)
    intro v _; rw [←card_filter]
    exact (card_le_card (fun b hb => (mem_filter.mp hb).2)).trans (visit_count A hr v)
  have massCap : ∀ b, (fiber b).card ≤ r^2 := card_in_tile A.inj hr
  have participants_le : ∀ b, (participants (fiber b) w).card ≤ (users b).card := by
    intro b; apply card_le_card
    intro v hv; obtain ⟨e, he, i, hwi⟩ := mem_participants.mp hv
    obtain ⟨he, hb⟩ := mem_filter.mp he
    have hv' := mem_supp.mpr ⟨i,hwi⟩
    exact mem_filter.mpr ⟨A.within _ he _ hv', mem_image.mpr ⟨e, mem_filter.mpr ⟨he,hv'⟩,hb⟩⟩
  suffices ∃ b ∈ I, (users b).card ≤ 16*K*(C+1)*r ∧ r^2 ≤ 16*K*(fiber b).card by
    obtain ⟨b, hb, hu, hm⟩ := this
    obtain ⟨hb1,hb2⟩ := mem_product.mp hb
    exact ⟨b,Nat.le_of_lt_succ (mem_range.mp hb1),Nat.le_of_lt_succ (mem_range.mp hb2),
      (participants_le b).trans hu,massCap b,hm⟩
  by_contra! hno
  have pointwise (b) (hb : b ∈ I) :
      16*K*(C+1)*(fiber b).card ≤ (C+1)*r^2+(users b).card*r := by
    by_cases hu : (users b).card ≤ 16*K*(C+1)*r
    · have hm := (hno b hb hu).le
      exact (show 16*K*(C+1)*(fiber b).card = (C+1)*(16*K*(fiber b).card) by ring).le.trans
        ((Nat.mul_le_mul_left _ hm).trans (Nat.le_add_right ..))
    · have h1 := Nat.mul_le_mul_left (16*K*(C+1)) (massCap b)
      have h2 := Nat.mul_le_mul_right r (le_of_not_ge hu)
      rw [pow_two, ←mul_assoc] at h1
      exact h1.trans (h2.trans (Nat.le_add_left ..))
  have bill := sum_le_sum pointwise
  rw [← mul_sum, sm, sum_add_distrib, sum_const, ← sum_mul] at bill
  have hbox : I.card * r^2 ≤ 4*n^2 := by
    have hl : (n/r+1)*r ≤ 2*n := by
      rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self n r; omega
    change (square _).card * _ ≤ _; rw [csq, ← mul_pow]
    simpa [mul_pow] using Nat.pow_le_pow_left hl 2
  have hclock : (C*n/r+1)*r ≤ (C+1)*n := by
    rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self ..) hrn
  have hload : (∑ b ∈ I, (users b).card)*r ≤ 4*(C+1)*n^2 := calc
    _ ≤ (n*((C*n/r+1)*4))*r := Nat.mul_le_mul_right _ (total.trans (Nat.mul_le_mul_right _ A.size))
    _ = 4*n*((C*n/r+1)*r) := by ring
    _ ≤ 4*n*((C+1)*n) := Nat.mul_le_mul_left _ hclock
    _ = _ := by ring
  have h1 : I.card • ((C+1)*r^2) ≤ (C+1)*(4*n^2) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_left_comm] using Nat.mul_le_mul_left (C+1) hbox
  have h2 := bill.trans (Nat.add_le_add h1 hload)
  have h3 := Nat.mul_le_mul_left (16*(C+1)) hd
  have hp : 0 < (C+1)*n^2 := by have : 0 < n := hr.trans_le hrn; positivity
  nlinarith only [h2,h3,hp]

/-- Single-scale packet with constants independent of `r`. In particular one can
choose `r` first from a fixed mixed bound and only then let the input grow. -/
theorem ClockChart.localize (A : ClockChart H P w n C) {K : ℕ}
    (hd : n^2 ≤ K*H.card) (hr : 0 < r) (hrn : r ≤ n) :
    Nonempty (Packet H w r (16*K*(C+1)) (16*K)) := by
  obtain ⟨b,_,_,hs,hm,hdn⟩ := A.exists_tile hd hr hrn
  exact ⟨⟨A.tileMarks r b, filter_subset .., hs, hm, hdn⟩⟩

end Erdos104.LittleTiles
