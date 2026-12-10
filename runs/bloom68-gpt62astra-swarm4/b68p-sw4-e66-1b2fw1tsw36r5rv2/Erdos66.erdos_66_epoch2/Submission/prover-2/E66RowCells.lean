import Submission.E66RowTags

/-! # Common exact-sum cells for the bad-wide table

The f54 high-block/low-borrow partition can be coarsened here: only the
*sum* of the two selected natural tags matters. Its remainder modulo the
small pitch is `n % m`, and its quotient is in `{0,1,2}`. The end with the
maximum pitch is actually wide, so its tag map is injective on the entire
wide range, even when the *other* end is narrow. This argument needs neither
a sign balance estimate nor a union over targets of unrelated slots.
-/
noncomputable section
namespace E66RowTags
open E66Layout E66NearRow E66NearKey E66MixedBad Finset
open scoped E66NearRow
variable {P : SitePlan} {s t M m n B : ℕ} {e : Link}

/-- Numerical two-pitch condition; no layout, frame or coloring fields. -/
structure Pitches (P : SitePlan) (s t : ℕ) : Prop where
  pos : 0 < small P s t
  nested : small P s t ∣ wide P s t
  twice : wide P s t ≤ 2*small P s t

theorem Pitches.swap (h : Pitches P s t) : Pitches P t s := by
  constructor
  · simpa only [small,min_comm (P.tagMod t)] using h.pos
  · simpa only [small,wide,min_comm (P.tagMod t),max_comm (P.tagMod t)] using h.nested
  · simpa only [small,wide,min_comm (P.tagMod t),max_comm (P.tagMod t)] using h.twice

theorem Pitches.large_pos (h : Pitches P s t) : 0 < wide P s t := h.pos.trans_le (min_le_max ..)

theorem Pitches.divides (h : Pitches P s t) :
    small P s t ∣ P.tagMod s ∧ small P s t ∣ P.tagMod t ∧
    P.tagMod s ∣ wide P s t ∧ P.tagMod t ∣ wide P s t := by
  have hh := h.nested
  rcases le_total (P.tagMod s) (P.tagMod t) with he|he
  · simp only [small,wide,min_eq_left he,max_eq_right he] at *; exact ⟨dvd_refl _,hh,hh,dvd_refl _⟩
  · simp only [small,wide,min_eq_right he,max_eq_left he] at *; exact ⟨hh,dvd_refl _,dvd_refl _,hh⟩

abbrev tagSum (P : SitePlan) (s t n z : ℕ) := ltag P s z + rtag P t (wide P s t) n z

theorem Pitches.mod_sum (h : Pitches P s t) (n z : ℕ) : tagSum P s t n z % small P s t = n % small P s t := by
  let m := small P s t
  let M := wide P s t
  have hr := (E66Slot.reflectDigit_add h.large_pos n z).of_dvd h.nested
  change (z % P.tagMod s + E66Slot.reflectDigit M n z % P.tagMod t) % m = n % m
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ h.divides.1,Nat.mod_mod_of_dvd _ h.divides.2.1,← Nat.add_mod,add_comm]
  exact hr

/-- Coarsen the four f54 cells by their resulting *exact* tag sum. `n` is
shared by every link, not a separate target per coordinate. -/
def piece (P : SitePlan) (s t n k : ℕ) : Finset ℕ :=
  (range (wide P s t)).filter fun z ↦ tagSum P s t n z / small P s t = k

theorem Pitches.sum_piece (h : Pitches P s t) {z k : ℕ} (hz : z∈piece P s t n k) :
    tagSum P s t n z = n%small P s t + small P s t*k := by
  have H := Nat.mod_add_div (tagSum P s t n z) (small P s t)
  rw [h.mod_sum,(mem_filter.mp hz).2] at H
  exact H.symm

theorem Pitches.cover (h : Pitches P s t) {z : ℕ} (hz : z < wide P s t) :
    ∃ k : Fin 3, z∈piece P s t n k := by
  have hs := h.pos; have hm := h.twice
  have hl := Nat.mod_lt z (hs.trans_le (min_le_left ..))
  have hr := Nat.mod_lt (E66Slot.reflectDigit (wide P s t) n z) (hs.trans_le (min_le_right ..))
  have he : tagSum P s t n z < 3 * small P s t := by
    change z % P.tagMod s + E66Slot.reflectDigit (wide P s t) n z % P.tagMod t < _
    dsimp only [wide,small] at *; omega
  exact ⟨⟨_,(Nat.div_lt_iff_lt_mul hs).mpr he⟩,mem_filter.mpr ⟨mem_range.mpr hz,rfl⟩⟩

/-- Only ONE end needs to be injective. If the right pitch is wide it is
cyclic reflection, not natural subtraction, that gives this injection. -/
theorem Pitches.injective (h : Pitches P s t) {U : Finset ℕ} (hU : U ⊆ range (wide P s t)) :
    Set.InjOn (ltag P s) U ∨ Set.InjOn (rtag P t (wide P s t) n) U := by
  have hz {z : ℕ} (h : z∈U) : z<wide P s t := mem_range.mp (hU h)
  rcases le_total (P.tagMod t) (P.tagMod s) with H|H
  · left; have eq : P.tagMod s = wide P s t := (max_eq_left H).symm
    intro x hx y hy e; simpa only [ltag,eq,Nat.mod_eq_of_lt (hz hx),Nat.mod_eq_of_lt (hz hy)] using e
  · right; have eq : P.tagMod t = wide P s t := (max_eq_right H).symm
    have hM := h.large_pos
    intro x hx y hy e
    have e' : E66Slot.reflectDigit (wide P s t) n x = E66Slot.reflectDigit (wide P s t) n y := calc
      _ = E66Slot.reflectDigit (wide P s t) n x % P.tagMod t := (Nat.mod_eq_of_lt (show _ < P.tagMod t from eq.symm ▸ E66Slot.reflectDigit_lt hM n x)).symm
      _ = _ := e
      _ = _ := Nat.mod_eq_of_lt (show _ < P.tagMod t from eq.symm ▸ E66Slot.reflectDigit_lt hM n y)
    have hc := (E66Slot.reflectDigit_add hM n x).trans (E66Slot.reflectDigit_add hM n y).symm
    rw [e'] at hc
    have hh := Nat.ModEq.add_left_cancel' _ hc
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hz hx),Nat.mod_eq_of_lt (hz hy)] using hh

/-- Fixed-sum grid primitive. This has a concrete `Factory` producer: unlike a
bound on `badWide`, the primitive fixes *one* link, slope sum and target, and
requires no agreement between native moduli for different physical links. -/
def CellLaw (P : SitePlan) (e : Link) (M B : ℕ) : Prop := ∀ (U : Finset ℕ) (l r : ℕ → ℕ),
  (∀ i∈U, l i<M ∧ r i<M) → (Set.InjOn l U ∨ Set.InjOn r U) → ∀ g : ℕ, (∀ i∈U, l i+r i=g) →
  ∀ X Y : ZMod (P.prime e.bits),
    (by classical exact (U.filter fun i ↦ ownCollision P e (l i) (r i) X Y).card) ≤ B

private def poseSet (P : SitePlan) (s t n : ℕ) (e : Link) (q : Pose × Pose) : Finset ℕ := open Classical in
  (range (wide P s t)).filter fun z ↦ ownCollision P e (ltag P s z) (rtag P t (wide P s t) n z)
    (targetX P e n q.1) (targetY P e n q.2)

theorem card_pose (h : Pitches P s t) (arith : CellLaw P e (wide P s t) B) (q : Pose × Pose) :
    (poseSet P s t n e q).card ≤ 3*B := by
  classical
  let M := wide P s t
  let bad z := ownCollision P e (ltag P s z) (rtag P t M n z) (targetX P e n q.1) (targetY P e n q.2)
  let cells (k : Fin 3) := (piece P s t n k).filter bad
  have H : poseSet P s t n e q ⊆ univ.biUnion cells := by
    intro z hz; obtain ⟨hz,hbad⟩ := mem_filter.mp hz
    obtain ⟨k,hk⟩ := h.cover (n:=n) (mem_range.mp hz)
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hk,hbad⟩⟩
  have bound (k : Fin 3) : (cells k).card ≤ B := by
    apply arith (piece P s t n k) (ltag P s) (rtag P t M n)
    · intro z _; exact ⟨(Nat.mod_lt _ (h.pos.trans_le (min_le_left ..))).trans_le (le_max_left ..),
        (Nat.mod_lt _ (h.pos.trans_le (min_le_right ..))).trans_le (le_max_right ..)⟩
    · exact h.injective (filter_subset ..)
    · exact fun _ hz ↦ h.sum_piece hz
  exact (card_le_card H).trans ((card_biUnion_le_card_mul _ _ B (fun k _ ↦ bound k)).trans_eq (by simp))

/-- Separate per-width allowances, sixteen pose pairs, three exact sums. -/
theorem card_rowTags (h : Pitches P s t) (E : Finset Link) (allow : Link → ℕ)
    (arith : ∀ e∈E, CellLaw P e (wide P s t) (allow e)) :
    (rowTags P s t (wide P s t) n E).card ≤ ∑ e∈E, 48*allow e := by
  classical
  let G (e : Link) := (univ : Finset (Pose × Pose)).biUnion (poseSet P s t n e)
  have H : rowTags P s t (wide P s t) n E ⊆ E.biUnion G := by
    intro z hz; obtain ⟨hz,e,he,x,y,hh⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_filter.mpr ⟨hz,hh⟩⟩⟩
  apply (card_le_card H).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum; intro e he
  apply (card_biUnion_le_card_mul _ _ _ (fun q _ ↦ card_pose h (arith e he) q)).trans_eq
  rw [show (univ : Finset (Pose × Pose)).card = 16 by decide]; omega

theorem card_badWide (h : Pitches P s t) (arith : ∀ e∈protect P s, CellLaw P e (wide P s t) B) :
    (badWide P s t (wide P s t) n).card ≤ (protect P s).card*(48*B) :=
  (card_rowTags h _ (fun _ ↦ B) arith).trans_eq (by simp)

theorem card_bothTags (h : Pitches P s t)
    (arith : ∀ e∈protect P s ∪ protect P t, CellLaw P e (wide P s t) B) :
    (bothTags P s t (wide P s t) n).card ≤ ((protect P s).card+(protect P t).card)*(48*B) := by
  have H : wide P t s = wide P s t := max_comm ..
  have l := card_badWide (n:=n) h (fun e he ↦ arith e (mem_union_left _ he))
  have r := card_badWide (n:=n) h.swap (fun e he ↦ H ▸ arith e (mem_union_right _ he))
  rw [H] at r
  exact (card_union_le ..).trans ((Nat.add_le_add l (card_image_le.trans r)).trans_eq (add_mul ..).symm)
end E66RowTags
