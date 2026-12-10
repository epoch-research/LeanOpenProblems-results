import Submission.E66MixedClip

/-! # Bad wide residues for the two true endpoint rows

`bothTags` is the table one can precompute without an actual data digit or carry:
for each protected link try all sixteen pairs of poses, in each endpoint's own
orientation. `trueTags` is the exact projection of the actual occurrences. It
may be smaller. A failed *repeat guard* by itself is not a row collision.
-/
noncomputable section
namespace E66RowTags
open E66Layout E66NearRow E66NearMeta E66NearKey E66MixedBad Finset
open scoped E66NearRow
variable {P : SitePlan} {s t M m n a b : ℕ} {e : Link}

abbrev wide (P : SitePlan) (s t : ℕ) := max (P.tagMod s) (P.tagMod t)
abbrev small (P : SitePlan) (s t : ℕ) := min (P.tagMod s) (P.tagMod t)

/-- Single orientation, arbitrary previously selected link menu. -/
def rowTags (P : SitePlan) (s t M n : ℕ) (E : Finset Link) : Finset ℕ :=
  open Classical in (range M).filter fun z ↦ ∃ e ∈ E, ∃ qx qy : Pose,
    ownCollision P e (ltag P s z) (rtag P t M n z) (targetX P e n qx) (targetY P e n qy)

@[simp] theorem rowTags_protect (P : SitePlan) (s t M n : ℕ) :
    rowTags P s t M n (protect P s) = badWide P s t M n := rfl

/-- Union in the *left* wide coordinate; the second table is reflected, not
just evaluated on the same coordinate with the era labels swapped. -/
def bothTags (P : SitePlan) (s t M n : ℕ) : Finset ℕ :=
  badWide P s t M n ∪ (badWide P t s M n).image (E66Slot.reflectDigit M n)

theorem bothTags_sub (hM : 0 < M) : bothTags P s t M n ⊆ range M := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact badWide_sub h
  · obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (E66Slot.reflectDigit_lt hM ..)

theorem rowTags_of_collision (hp : 0<M) (hl : P.tagMod s ∣ M) (hr : P.tagMod t ∣ M)
    (hab : a+b=n) {E : Finset Link} (he : e∈E) (h : collisionAt P e s t n a b) :
    a%M ∈ rowTags P s t M n E := by
  classical
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), e,he,pose P e.xs a b,pose P e.ys a b,?_⟩
  change ownCollision P e ((a%M)%P.tagMod s) (E66Slot.reflectDigit M n (a%M)%P.tagMod t) _ _
  have htag : b%M = E66Slot.reflectDigit M n (a%M) := E66Slot.partner_pad hp hab
  rw [Nat.mod_mod_of_dvd _ hl, ← htag, Nat.mod_mod_of_dvd _ hr]
  exact h

/-- Failure of the collision clause on at least one end, with literal true
poses including the inner pad carry. Does not test the flat masks or a price. -/
def TrueFailure (P : SitePlan) (s t n a b : ℕ) : Prop :=
  (∃ e∈protect P s, collisionAt P e s t n a b) ∨
  (∃ e∈protect P t, collisionAt P e t s n b a)

theorem mem_bothTags_of_true (hp : 0<M) (hl : P.tagMod s ∣ M) (hr : P.tagMod t ∣ M)
    (hab : a+b=n) (h : TrueFailure P s t n a b) : a%M ∈ bothTags P s t M n := by
  rcases h with ⟨e,he,h⟩|⟨e,he,h⟩
  · exact mem_union_left _ (rowTags_of_collision hp hl hr hab he h)
  · have hba : b+a=n := by omega
    exact mem_union_right _ (mem_image.mpr ⟨b%M,rowTags_of_collision hp hr hl hba he h,
      (E66Slot.partner_pad hp hba).symm⟩)

/-- A `¬Side` caused by a repeat tie still needs the separate repeat budget;
it is not silently forced into the bad-tag budget. -/
theorem failure_cases (hs : P.era a=s) (ht : P.era b=t)
    (h : ¬(Side P n a b ∧ Side P n b a)) :
    ¬Guarded P s n a ∨ ¬Guarded P t n b ∨ TrueFailure P s t n a b := by
  simp only [Side,hs,ht] at h
  unfold TrueFailure
  by_contra! h'
  exact h ⟨⟨h'.1,h'.2.2.1⟩,h'.2.1,h'.2.2.2⟩

/-- Every failure not accounted for by the two repeat guards is in the
precomputed reflected table, without a frame, carrier, or price assumption. -/
theorem not_side_witness (hp : 0<M) (hl : P.tagMod s ∣ M) (hr : P.tagMod t ∣ M)
    (hs : P.era a=s) (ht : P.era b=t) (hab : a+b=n) (h : ¬(Side P n a b ∧ Side P n b a)) :
    ¬Guarded P s n a ∨ ¬Guarded P t n b ∨ a%M ∈ bothTags P s t M n :=
  (failure_cases hs ht h).imp_right (Or.imp_right (mem_bothTags_of_true hp hl hr hab))

/-- Exact finset of actual bad residues before the shift gates. An arbitrary
near subwindow `S` is allowed, including the full `range (n+1)`. -/
def trueTags (P : SitePlan) (s t M n : ℕ) (S : Finset ℕ) := open Classical in
  (S.filter fun a ↦ a≤n ∧ P.era a=s ∧ P.era (n-a)=t ∧ TrueFailure P s t n a (n-a)).image (·%M)

theorem mem_trueTags {z : ℕ} {S : Finset ℕ} : z∈trueTags P s t M n S ↔
    ∃ a ∈ S, ∃ b, a+b=n ∧ P.era a=s ∧ P.era b=t ∧ TrueFailure P s t n a b ∧ a%M=z := by
  classical
  constructor
  · rintro h; obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hn,h₁,h₂,h₃⟩ := mem_filter.mp ha
    exact ⟨a,ha,n-a,by omega,h₁,h₂,h₃,rfl⟩
  · rintro ⟨a,ha,b,hn,h₁,h₂,h₃,rfl⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by omega,h₁,by simpa [show n-a=b by omega] using h₂,
      by simpa [show n-a=b by omega] using h₃⟩,rfl⟩

theorem trueTags_sub (hp : 0<M) (hl : P.tagMod s ∣ M) (hr : P.tagMod t ∣ M) (S : Finset ℕ) :
    trueTags P s t M n S ⊆ bothTags P s t M n := by
  intro z hz
  obtain ⟨a,_,b,h,_,_,hf,rfl⟩ := mem_trueTags.mp hz
  exact mem_bothTags_of_true hp hl hr h hf

/-- No input window: the exact set of wide residues realized by one or more
true collisions at actual nonnegative summands with these eras and target. -/
abbrev allTrueTags (P : SitePlan) (s t n : ℕ) := trueTags P s t (wide P s t) n (range (n+1))

theorem mem_allTrueTags {z : ℕ} : z ∈ allTrueTags P s t n ↔
    ∃ a b, a+b=n ∧ P.era a=s ∧ P.era b=t ∧ TrueFailure P s t n a b ∧ a%(wide P s t)=z := by
  rw [allTrueTags,mem_trueTags]; constructor
  · rintro ⟨a,_,b,h⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨a,mem_range.mpr (by have := h.1; omega),b,h⟩

end E66RowTags
