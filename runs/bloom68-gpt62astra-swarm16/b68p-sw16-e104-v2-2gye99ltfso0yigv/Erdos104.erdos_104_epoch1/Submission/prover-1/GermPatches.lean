import Mathlib

/-!
# Bounded moving finite sets in an ultraproduct

`lift U S` is a `Finset` of ordinary Mathlib germs. Under `Bounded U S`, its
members are exactly the germs eventually in `S`. Its chosen representatives
(`draw`) give an actual bijection onto `S i` for `U`-almost every `i`, so all
cardinalities here are ordinary natural numbers. No slice, nor even the
ambient point type, is required to be nonempty. The lift of an unbounded
family is totalized to the empty finset; membership transfer requires a bound.

* `mem_lift`, `eventually_card`, `card_lift_of_eventually_eq`, `draw_lift`:
  representative, size, and simultaneous relabeling interfaces.
* `eval`, `fiber`, and the `lift_*` lemmas transport ordinary finite-set operations.
* `represents_pull hT C` realizes any external predicate on one bounded parent.
  `Represents` composes under Boolean operations and bounded quantifiers.
* `eventually_card_mixed_all` uses one labeling on all scales of a finite target;
  `expands_iff` transfers expansion for every cut without enumerating masks.
-/

noncomputable section

namespace Erdos104.GermPatches

open Filter Finset
open scoped Classical

variable {ι A B V : Type*}

/-- A point of the ultrapower. -/
abbrev Point (U : Ultrafilter ι) (V : Type*) := Germ (U : Filter ι) V

/-- Pass from a sequence to its point. This is definitionally the Mathlib coercion. -/
abbrev germ (U : Ultrafilter ι) (x : ι → V) : Point U V := Germ.ofFun x

/-- One global choice of a representative for each point, independent of the patch. -/
def rep (U : Ultrafilter ι) (x : Point U V) : ι → V := Quotient.out x

@[simp] theorem germ_rep (U : Ultrafilter ι) (x : Point U V) : germ U (rep U x) = x :=
  Quotient.out_eq x

theorem germ_eq_iff (U : Ultrafilter ι) {x y : ι → V} : germ U x = germ U y ↔ x =ᶠ[U] y :=
  Germ.coe_eq

theorem rep_germ (U : Ultrafilter ι) (x : ι → V) : rep U (germ U x) =ᶠ[U] x :=
  (germ_eq_iff U).mp (germ_rep U _)

/-- Evaluate an index-dependent function on a germ. -/
def eval (U : Ultrafilter ι) (f : ι → A → B) (x : Point U A) : Point U B :=
  Germ.map₂ (fun (g : A → B) a => g a) (germ U f) x

@[simp] theorem eval_germ (U : Ultrafilter ι) (f : ι → A → B) (x : ι → A) :
    eval U f (germ U x) = germ U (fun i => f i (x i)) := rfl

/-- The ordinary germ predicate induced by index-dependent tests. -/
def test (U : Ultrafilter ι) (p : ι → V → Prop) (x : Point U V) : Prop :=
  Germ.LiftRel (fun (q : V → Prop) v => q v) (germ U p) x

@[simp] theorem test_germ (U : Ultrafilter ι) (p : ι → V → Prop) (x : ι → V) :
    test U p (germ U x) ↔ ∀ᶠ i in U, p i (x i) := Iff.rfl

/-- An eventual standard cardinality bound, not a bound at every index. -/
def Bounded (U : Ultrafilter ι) (S : ι → Finset V) : Prop :=
  ∃ M : ℕ, ∀ᶠ i in U, (S i).card ≤ M

variable {U : Ultrafilter ι} {S T : ι → Finset V}

theorem Bounded.mono (hT : Bounded U T) (h : ∀ᶠ i in U, S i ⊆ T i) : Bounded U S := by
  obtain ⟨M, hM⟩ := hT
  exact ⟨M, h.and hM |>.mono fun _ hi => (card_le_card hi.1).trans hi.2⟩

theorem bounded_of_card_eq {n : ℕ} (h : ∀ᶠ i in U, (S i).card = n) : Bounded U S :=
  ⟨n, h.mono fun _ hi => hi.le⟩

theorem Bounded.exists_card (h : Bounded U S) : ∃ n : ℕ, ∀ᶠ i in U, (S i).card = n := by
  obtain ⟨M, hM⟩ := h
  have h' : ∀ᶠ i in U, ∃ j : Fin (M + 1), (S i).card = j.val :=
    hM.mono fun i hi => ⟨⟨(S i).card, Nat.lt_succ_of_le hi⟩, rfl⟩
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp h'
  exact ⟨j.val, hj⟩

/-- Evaluate the chosen representatives of a finite external set at `i`. -/
def draw (U : Ultrafilter ι) (t : Finset (Point U V)) (i : ι) : Finset V :=
  t.image fun x => rep U x i

theorem eventually_injOn_rep (U : Ultrafilter ι) (t : Finset (Point U V)) :
    ∀ᶠ i in U, Set.InjOn (fun x : Point U V => rep U x i) (t : Set (Point U V)) := by
  change ∀ᶠ i in U, ∀ x ∈ t, ∀ y ∈ t, rep U x i = rep U y i → x = y
  refine (eventually_all_finset t).2 fun x _ => (eventually_all_finset t).2 fun y _ => ?_
  apply Ultrafilter.eventually_imp.mpr
  intro h
  exact Eventually.of_forall fun _ => by simpa only [germ_rep] using (germ_eq_iff U).mpr h

theorem eventually_card_draw (U : Ultrafilter ι) (t : Finset (Point U V)) :
    ∀ᶠ i in U, (draw U t i).card = t.card :=
  (eventually_injOn_rep U t).mono fun _ hi => card_image_of_injOn hi

theorem mem_iff_eventually_mem_draw (U : Ultrafilter ι) (t : Finset (Point U V)) (x : ι → V) :
    germ U x ∈ t ↔ ∀ᶠ i in U, x i ∈ draw U t i := by
  simp only [draw, mem_image]
  change germ U x ∈ t ↔ ∀ᶠ i in U, ∃ a ∈ (t : Set (Point U V)), rep U a i = x i
  rw [Ultrafilter.eventually_exists_mem_iff (f := U) (P := fun a i => rep U a i = x i) t.finite_toSet]
  constructor
  · exact fun hx => ⟨germ U x, hx, rep_germ U x⟩
  · rintro ⟨y, hy, h⟩
    have he : y = germ U x := by simpa only [germ_rep] using (germ_eq_iff U).mpr h
    exact he ▸ hy

private theorem exists_draw (h : Bounded U S) : ∃ t, draw U t =ᶠ[U] S := by
  obtain ⟨n, hn⟩ := h.exists_card
  obtain ⟨i₀, h₀⟩ := hn.exists
  -- The good slice `i₀` supplies a fallback *table*, including when n=0 and V is empty.
  let tab (i : ι) (j : Fin n) : V := if hi : (S i).card = n then
    ((Finset.equivFinOfCardEq hi).symm j).val else ((Finset.equivFinOfCardEq h₀).symm j).val
  let col (j : Fin n) := germ U (fun i => tab i j)
  refine ⟨univ.image col, ?_⟩
  have hcol : ∀ᶠ i in U, ∀ j, rep U (col j) i = tab i j :=
    eventually_all.mpr fun j => rep_germ U _
  filter_upwards [hn, hcol] with i hi hci
  ext v
  simp only [draw, image_image, mem_image, mem_univ, true_and, Function.comp_apply, hci]
  constructor
  · rintro ⟨j, rfl⟩
    simpa only [tab, dif_pos hi] using ((Finset.equivFinOfCardEq hi).symm j).property
  · intro hv
    exact ⟨Finset.equivFinOfCardEq hi ⟨v, hv⟩, by simp [tab, hi]⟩

/-- Decode a germ of finite sets. The default on unbounded inputs is `∅`. -/
def toFinset (U : Ultrafilter ι) (s : Point U (Finset V)) : Finset (Point U V) :=
  if h : ∃ t, germ U (draw U t) = s then h.choose else ∅

/-- The finite patch of ultraproduct points. Apply `mem_lift` under an eventual bound. -/
def lift (U : Ultrafilter ι) (S : ι → Finset V) : Finset (Point U V) :=
  toFinset U (germ U S)

theorem lift_congr (h : S =ᶠ[U] T) : lift U S = lift U T := congrArg (toFinset U) h.germ_eq

theorem draw_lift (hS : Bounded U S) : draw U (lift U S) =ᶠ[U] S := by
  obtain ⟨t, ht⟩ := exists_draw hS
  have h : ∃ t, germ U (draw U t) = germ U S := ⟨t, ht.germ_eq⟩
  simpa only [lift, toFinset, dif_pos h] using (germ_eq_iff U).mp h.choose_spec

/-- Membership works with *any* representative, not only the chosen one. -/
theorem mem_lift (hS : Bounded U S) (x : ι → V) :
    germ U x ∈ lift U S ↔ ∀ᶠ i in U, x i ∈ S i :=
  (mem_iff_eventually_mem_draw U _ x).trans <|
    eventually_congr ((draw_lift hS).mono fun i hi => by rw [hi])

theorem mem_lift_rep (hS : Bounded U S) (x : Point U V) :
    x ∈ lift U S ↔ ∀ᶠ i in U, rep U x i ∈ S i := by
  simpa only [germ_rep] using mem_lift hS (rep U x)

theorem coe_lift (hS : Bounded U S) : (lift U S : Set (Point U V)) =
    {x | Germ.LiftRel (fun (v : V) (s : Finset V) => v ∈ s) x (germ U S)} := by
  ext x
  induction x using Germ.inductionOn with | h x => exact mem_lift hS x

theorem finite_eventual_members (hS : Bounded U S) :
    {x | Germ.LiftRel (fun (v : V) (s : Finset V) => v ∈ s) x (germ U S)}.Finite :=
  coe_lift hS ▸ (lift U S).finite_toSet

/-- Cardinalities stabilize along `U` to the actual cardinality of the lift. -/
theorem eventually_card (hS : Bounded U S) : ∀ᶠ i in U, (S i).card = (lift U S).card := by
  filter_upwards [draw_lift hS, eventually_card_draw U (lift U S)] with i hi hcard
  rwa [← hi]

theorem card_lift_of_eventually_eq {n : ℕ} (h : ∀ᶠ i in U, (S i).card = n) :
    (lift U S).card = n :=
  ((eventually_card (bounded_of_card_eq h)).and h).exists.elim fun _ hi => hi.1.symm.trans hi.2

theorem card_lift_le {M : ℕ} (h : ∀ᶠ i in U, (S i).card ≤ M) : (lift U S).card ≤ M :=
  ((eventually_card ⟨M, h⟩).and h).exists.elim fun _ hi => hi.1 ▸ hi.2

theorem lift_of_not_bounded (h : ¬Bounded U S) : lift U S = ∅ := by
  unfold lift toFinset; split
  · rename_i hex
    obtain ⟨t, ht⟩ := hex
    exact (h (bounded_of_card_eq (((germ_eq_iff U).mp ht).and (eventually_card_draw U t) |>.mono
      fun _ hi => hi.1 ▸ hi.2))).elim
  · rfl

theorem bounded_draw (U : Ultrafilter ι) (t : Finset (Point U V)) : Bounded U (draw U t) :=
  bounded_of_card_eq (eventually_card_draw U t)

@[simp] theorem lift_draw (U : Ultrafilter ι) (t : Finset (Point U V)) : lift U (draw U t) = t := by
  ext x
  induction x using Germ.inductionOn with
  | h x => exact (mem_lift (bounded_draw U t) x).trans (mem_iff_eventually_mem_draw U t x).symm

/-- Equality and subset of bounded patches reflect as well as preserve eventual facts. -/
theorem lift_subset_iff (hS : Bounded U S) (hT : Bounded U T) :
    lift U S ⊆ lift U T ↔ ∀ᶠ i in U, S i ⊆ T i := by
  constructor
  · intro h
    filter_upwards [draw_lift hS, draw_lift hT] with i hi hj
    rw [← hi, ← hj]; exact Finset.image_mono _ h
  · intro h x hx
    exact (mem_lift_rep hT x).mpr (((mem_lift_rep hS x).mp hx).and h |>.mono fun _ hi => hi.2 hi.1)

theorem lift_eq_iff (hS : Bounded U S) (hT : Bounded U T) : lift U S = lift U T ↔ S =ᶠ[U] T := by
  refine ⟨fun h => ?_, lift_congr⟩
  exact (draw_lift hS).symm.trans (h ▸ draw_lift hT)

theorem lift_eq_of_draw {t : Finset (Point U V)} (h : draw U t =ᶠ[U] S) : lift U S = t :=
  (lift_congr h).symm.trans (lift_draw U t)

/-- Simultaneous relabeling, not just equality of cardinalities. -/
theorem eventually_bijOn_rep (hS : Bounded U S) :
    ∀ᶠ i in U, Set.BijOn (fun x : Point U V => rep U x i) (lift U S) (S i) := by
  filter_upwards [draw_lift hS, eventually_injOn_rep U (lift U S)] with i hi hinj
  rw [← hi, draw, coe_image]
  exact hinj.bijOn_image

/-- Extensionality using arbitrary representative sequences. -/
theorem lift_ext (hS : Bounded U S) {t : Finset (Point U V)}
    (h : ∀ x : ι → V, germ U x ∈ t ↔ ∀ᶠ i in U, x i ∈ S i) : lift U S = t := by
  ext x
  induction x using Germ.inductionOn with | h x => exact (mem_lift hS x).trans (h x).symm

theorem Bounded.union [DecidableEq V] (hS : Bounded U S) (hT : Bounded U T) : Bounded U (fun i => S i ∪ T i) := by
  obtain ⟨m, hm⟩ := hS; obtain ⟨n, hn⟩ := hT
  exact ⟨m + n, hm.and hn |>.mono fun i hi => (card_union_le (S i) (T i)).trans (Nat.add_le_add hi.1 hi.2)⟩

theorem lift_union [DecidableEq V] [DecidableEq (Point U V)] (hS : Bounded U S) (hT : Bounded U T) :
    lift U (fun i => S i ∪ T i) = lift U S ∪ lift U T := by
  apply lift_ext (hS.union hT); intro x
  simp only [mem_union, mem_lift hS, mem_lift hT, Ultrafilter.eventually_or]

theorem lift_inter [DecidableEq V] [DecidableEq (Point U V)] (hS : Bounded U S) (hT : Bounded U T) :
    lift U (fun i => S i ∩ T i) = lift U S ∩ lift U T := by
  apply lift_ext (hS.mono (Eventually.of_forall fun _ => inter_subset_left)); intro x
  simp only [mem_inter, mem_lift hS, mem_lift hT, eventually_and]

theorem lift_sdiff [DecidableEq V] [DecidableEq (Point U V)] (hS : Bounded U S) (hT : Bounded U T) :
    lift U (fun i => S i \ T i) = lift U S \ lift U T := by
  apply lift_ext (hS.mono (Eventually.of_forall fun _ => sdiff_subset)); intro x
  simp only [Finset.mem_sdiff, mem_lift hS, mem_lift hT, eventually_and, Ultrafilter.eventually_not]

theorem Bounded.image [DecidableEq B] (hS : Bounded U S) (f : ι → V → B) :
    Bounded U (fun i => (S i).image (f i)) := by
  obtain ⟨m, hm⟩ := hS
  exact ⟨m, hm.mono fun _ hi => card_image_le.trans hi⟩

/-- The varying map commutes with taking the finite image; it need not be injective. -/
theorem lift_image [DecidableEq B] [DecidableEq (Point U B)] (hS : Bounded U S) (f : ι → V → B) :
    lift U (fun i => (S i).image (f i)) = (lift U S).image (eval U f) := by
  apply lift_eq_of_draw
  have h : ∀ᶠ i in U, ∀ x ∈ lift U S, rep U (eval U f x) i = f i (rep U x i) := by
    refine (eventually_all_finset _).2 fun x _ => (germ_eq_iff U).mp ?_
    rw [germ_rep, ← eval_germ, germ_rep]
  filter_upwards [draw_lift hS, h] with i hi he
  rw [← hi]; simp only [draw, image_image]; convert! image_congr he using 2

/-- A slice predicate represents an external test *on this domain only*. -/
def Represents (U : Ultrafilter ι) (S : ι → Finset V) (C : Point U V → Prop)
    (p : ι → V → Prop) : Prop :=
  ∀ x : ι → V, (∀ᶠ i in U, x i ∈ S i) → (C (germ U x) ↔ ∀ᶠ i in U, p i (x i))

variable {C D : Point U V → Prop} {p q : ι → V → Prop}

theorem represents_test (U : Ultrafilter ι) (S : ι → Finset V) (p : ι → V → Prop) :
    Represents U S (test U p) p := fun _ _ => Iff.rfl

theorem Represents.mono (h : Represents U T C p) (hs : ∀ᶠ i in U, S i ⊆ T i) : Represents U S C p :=
  fun x hx => h x (hs.and hx |>.mono fun _ hi => hi.1 hi.2)

theorem Represents.not (h : Represents U S C p) : Represents U S (fun x => ¬C x) (fun i x => ¬p i x) :=
  fun x hx => (not_congr (h x hx)).trans Ultrafilter.eventually_not.symm

theorem Represents.and (h : Represents U S C p) (k : Represents U S D q) :
    Represents U S (fun x => C x ∧ D x) (fun i x => p i x ∧ q i x) :=
  fun x hx => (and_congr (h x hx) (k x hx)).trans eventually_and.symm

theorem Represents.or (h : Represents U S C p) (k : Represents U S D q) :
    Represents U S (fun x => C x ∨ D x) (fun i x => p i x ∨ q i x) :=
  fun x hx => (or_congr (h x hx) (k x hx)).trans Ultrafilter.eventually_or.symm

theorem Represents.imp (h : Represents U S C p) (k : Represents U S D q) :
    Represents U S (fun x => C x → D x) (fun i x => p i x → q i x) :=
  fun x hx => (imp_congr (h x hx) (k x hx)).trans Ultrafilter.eventually_imp.symm

/-- A single index-dependent predicate for *all* sequences in `S`, obtained by
 drawing the positive part of its lift. It is not a global internal definition of `C`. -/
def pull (U : Ultrafilter ι) (S : ι → Finset V) (C : Point U V → Prop) (i : ι) (v : V) : Prop :=
  v ∈ draw U ((lift U S).filter C) i

theorem represents_pull (hS : Bounded U S) (C : Point U V → Prop) : Represents U S C (pull U S C) := by
  intro x hx
  exact (by simp only [mem_filter, (mem_lift hS x).mpr hx, true_and] :
    C (germ U x) ↔ germ U x ∈ (lift U S).filter C).trans (mem_iff_eventually_mem_draw U _ x)

theorem exists_pull (hS : Bounded U S) (C : Point U V → Prop) :
    ∃ p : ι → V → Prop, Represents U S C p := ⟨pull U S C, represents_pull hS C⟩

theorem Bounded.filter (hS : Bounded U S) (p : ι → V → Prop) [∀ i, DecidablePred (p i)] :
    Bounded U (fun i => (S i).filter (p i)) := hS.mono (Eventually.of_forall fun _ => filter_subset ..)

theorem Represents.lift_filter (h : Represents U S C p) (hS : Bounded U S) [∀ i, DecidablePred (p i)] [DecidablePred C] :
    lift U (fun i => (S i).filter (p i)) = (lift U S).filter C := by
  apply lift_ext (hS.filter p); intro x
  simp only [mem_filter, mem_lift hS, eventually_and]
  exact and_congr_right (h x)

theorem lift_filter (hS : Bounded U S) (p : ι → V → Prop) [∀ i, DecidablePred (p i)] [DecidablePred (test U p)] :
    lift U (fun i => (S i).filter (p i)) = (lift U S).filter (test U p) :=
  (represents_test U S p).lift_filter hS

/-- Count the passing elements; both positive and negative tests are allowed. -/
theorem Represents.eventually_count (h : Represents U S C p) (hS : Bounded U S) [∀ i, DecidablePred (p i)] [DecidablePred C] :
    ∀ᶠ i in U, ((S i).filter (p i)).card = ((lift U S).filter C).card :=
  h.lift_filter hS ▸ eventually_card (hS.filter p)

/-- Commuting an existential with passage to *moving* witnesses. The witness
 may be arbitrary off a large set; the proof works even for an empty type. -/
theorem eventually_exists_seq {r : ι → A → Prop} :
    (∀ᶠ i in U, ∃ a, r i a) ↔ ∃ a : ι → A, ∀ᶠ i in U, r i (a i) := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha.mono fun i hi => ⟨a i, hi⟩⟩
  obtain ⟨_, a₀, _⟩ := h.exists
  exact ⟨fun i => if hi : ∃ a, r i a then hi.choose else a₀,
    h.mono fun i hi => by simpa only [dif_pos hi] using hi.choose_spec⟩

theorem eventually_forall_seq {r : ι → A → Prop} :
    (∀ᶠ i in U, ∀ a, r i a) ↔ ∀ a : ι → A, ∀ᶠ i in U, r i (a i) := by
  refine ⟨fun h a => h.mono fun i hi => hi (a i), fun h => ?_⟩
  by_contra! hn
  obtain ⟨a, ha⟩ := eventually_exists_seq.mp hn
  exact (Ultrafilter.eventually_not.mp ha) (h a)

theorem Represents.exists_mem (h : Represents U S C p) (hS : Bounded U S) :
    (∃ x ∈ lift U S, C x) ↔ ∀ᶠ i in U, ∃ v ∈ S i, p i v := by
  rw [eventually_exists_seq]; constructor
  · rintro ⟨x, hx, hc⟩
    have hr := (mem_lift_rep hS x).mp hx
    exact ⟨rep U x, hr.and ((h _ hr).mp (by simpa only [germ_rep] using hc))⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hm, hp⟩ := eventually_and.mp hx
    exact ⟨germ U x, (mem_lift hS x).mpr hm, (h x hm).mpr hp⟩

theorem Represents.forall_mem (h : Represents U S C p) (hS : Bounded U S) :
    (∀ x ∈ lift U S, C x) ↔ ∀ᶠ i in U, ∀ v ∈ S i, p i v := by
  rw [eventually_forall_seq]; constructor
  · intro H x; apply Ultrafilter.eventually_imp.mpr; intro hx
    exact (h x hx).mp (H _ ((mem_lift hS x).mpr hx))
  · intro H x hx; have hm := (mem_lift_rep hS x).mp hx
    simpa only [germ_rep] using (h _ hm).mpr (hm.mp (H (rep U x)))

/-- Transfer a quantifier over *all cuts* of a bounded patch, without listing masks. -/
theorem forall_subsets_iff (hS : Bounded U S) {P : Finset (Point U V) → Prop}
    {Q : ι → Finset V → Prop} (h : ∀ T : ι → Finset V, (∀ᶠ i in U, T i ⊆ S i) →
      (P (lift U T) ↔ ∀ᶠ i in U, Q i (T i))) :
    (∀ t ⊆ lift U S, P t) ↔ ∀ᶠ i in U, ∀ t ⊆ S i, Q i t := by
  rw [eventually_forall_seq]; constructor
  · intro hp T; apply Ultrafilter.eventually_imp.mpr; intro hT
    exact (h T hT).mp (hp _ ((lift_subset_iff (hS.mono hT) hS).mpr hT))
  · intro hq t ht
    have hd : ∀ᶠ i in U, draw U t i ⊆ S i := (lift_subset_iff (bounded_draw U t) hS).mp (by simpa)
    simpa only [lift_draw] using (h _ hd).mpr (hd.mp (hq (draw U t)))

theorem Represents.eventually_iff (h : Represents U S C p) (x : ι → V) (hx : ∀ᶠ i in U, x i ∈ S i) :
    ∀ᶠ i in U, p i (x i) ↔ C (germ U x) := by
  by_cases hc : C (germ U x)
  · exact ((h x hx).mp hc).mono fun _ hi => iff_of_true hi hc
  · exact ((h.not x hx).mp hc).mono fun _ hi => iff_of_false hi hc

/-- Any two realizations of the same external label agree on the whole moving domain, eventually. -/
theorem Represents.unique_on (h : Represents U S C p) (k : Represents U S C q) :
    ∀ᶠ i in U, ∀ v ∈ S i, p i v ↔ q i v := by
  apply eventually_forall_seq.mpr; intro x; apply Ultrafilter.eventually_imp.mpr; intro hx
  filter_upwards [h.eventually_iff x hx, k.eventually_iff x hx] with i hi hj using hi.trans hj.symm

/-- A sum of varying weights takes its value in the ultrapower of the additive monoid.
 The weights themselves do *not* need to be bounded or eventually standard. -/
theorem sum_eval {W : Type*} [AddCommMonoid W] (hS : Bounded U S) (w : ι → V → W) :
    ∑ x ∈ lift U S, eval U w x = germ U (fun i => ∑ a ∈ S i, w i a) := by
  let f (x : Point U V) (i : ι) := w i (rep U x i)
  calc
    _ = ∑ x ∈ lift U S, Germ.coeAddHom (U : Filter ι) (f x) := by
      apply sum_congr rfl; intro x _
      change eval U w x = germ U (fun i => w i (rep U x i))
      rw [← eval_germ, germ_rep]
    _ = Germ.coeAddHom (U : Filter ι) (∑ x ∈ lift U S, f x) := (map_sum ..).symm
    _ = _ := by
      apply (germ_eq_iff U).mpr
      filter_upwards [draw_lift hS, eventually_injOn_rep U (lift U S)] with i hi hinj
      rw [Finset.sum_apply, ← hi]; exact (sum_image (f := w i) hinj).symm

/-- For standard weights that agree along representatives, equality of sums is eventual. -/
theorem eventually_sum {W : Type*} [AddCommMonoid W] (hS : Bounded U S)
    (w : ι → V → W) (c : Point U V → W) (hw : ∀ x : ι → V, (∀ᶠ i in U, x i ∈ S i) →
      ∀ᶠ i in U, w i (x i) = c (germ U x)) :
    ∀ᶠ i in U, ∑ a ∈ S i, w i a = ∑ x ∈ lift U S, c x := by
  have h : ∀ᶠ i in U, ∀ x ∈ lift U S, w i (rep U x i) = c x := by
    refine (eventually_all_finset _).2 fun x hx => ?_
    simpa only [germ_rep] using hw _ ((mem_lift_rep hS x).mp hx)
  filter_upwards [draw_lift hS, eventually_injOn_rep U (lift U S), h] with i hi hinj hwi
  rw [← hi, draw, sum_image hinj]; exact sum_congr rfl hwi

variable {E : Type*} {H : ι → Finset E} {F : ι → E → Finset V}

/-- The lifted fiber/support at a germ of keys. No representative appears in its arguments. -/
def fiber (U : Ultrafilter ι) (F : ι → E → Finset V) (e : Point U E) : Finset (Point U V) :=
  toFinset U (eval U F e)

@[simp] theorem fiber_germ (U : Ultrafilter ι) (F : ι → E → Finset V) (e : ι → E) :
    fiber U F (germ U e) = lift U (fun i => F i (e i)) := rfl

/-- Fiber bounds are required only for keys in the patch. -/
def FibersBounded (U : Ultrafilter ι) (H : ι → Finset E) (F : ι → E → Finset V) : Prop :=
  ∀ e : ι → E, (∀ᶠ i in U, e i ∈ H i) → Bounded U (fun i => F i (e i))

theorem FibersBounded.of_le {M : ℕ} (h : ∀ᶠ i in U, ∀ e ∈ H i, (F i e).card ≤ M) :
    FibersBounded U H F := fun e he => ⟨M, h.and he |>.mono fun i hi => hi.1 (e i) hi.2⟩

theorem FibersBounded.of_subset (hT : Bounded U T) (h : ∀ᶠ i in U, ∀ e ∈ H i, F i e ⊆ T i) :
    FibersBounded U H F := fun e he => hT.mono (h.and he |>.mono fun i hi => hi.1 (e i) hi.2)

theorem FibersBounded.mono {H' : ι → Finset E} (hf : FibersBounded U H F) (h : ∀ᶠ i in U, H' i ⊆ H i) :
    FibersBounded U H' F := fun e he => hf e (h.and he |>.mono fun _ hi => hi.1 hi.2)

theorem draw_biUnion [DecidableEq V] [DecidableEq (Point U V)] (hH : Bounded U H) (hf : FibersBounded U H F) :
    draw U ((lift U H).biUnion (fiber U F)) =ᶠ[U] fun i => (H i).biUnion (F i) := by
  have h : ∀ᶠ i in U, ∀ e ∈ lift U H, draw U (fiber U F e) i = F i (rep U e i) := by
    refine (eventually_all_finset _).2 fun e he => ?_
    have hd := draw_lift (hf _ ((mem_lift_rep hH e).mp he))
    change draw U (fiber U F e) =ᶠ[U] (fun i => F i (rep U e i))
    simpa only [← fiber_germ, germ_rep] using hd
  filter_upwards [draw_lift hH, h] with i hi he
  rw [← hi]; simp only [draw, biUnion_image, image_biUnion]; convert! biUnion_congr rfl he using 2

theorem lift_biUnion [DecidableEq V] [DecidableEq (Point U V)] (hH : Bounded U H) (hf : FibersBounded U H F) :
    lift U (fun i => (H i).biUnion (F i)) = (lift U H).biUnion (fiber U F) :=
  lift_eq_of_draw (draw_biUnion hH hf)

theorem Bounded.biUnion [DecidableEq V] (hH : Bounded U H) (hf : FibersBounded U H F) :
    Bounded U (fun i => (H i).biUnion (F i)) :=
  (bounded_draw U _).mono ((draw_biUnion hH hf).mono fun _ hi => hi.ge)

/-- Bounded existential in a dependent support family, including an arbitrary formula in the body. -/
theorem represents_bexists (hf : FibersBounded U H F)
    {R : Point U E → Point U V → Prop} {r : ι → E → V → Prop}
    (body : ∀ e : ι → E, (∀ᶠ i in U, e i ∈ H i) →
      Represents U (fun i => F i (e i)) (R (germ U e)) (fun i => r i (e i))) :
    Represents U H (fun e => ∃ v ∈ fiber U F e, R e v) (fun i e => ∃ v ∈ F i e, r i e v) :=
  fun e he => (body e he).exists_mem (hf e he)

theorem represents_bforall (hf : FibersBounded U H F)
    {R : Point U E → Point U V → Prop} {r : ι → E → V → Prop}
    (body : ∀ e : ι → E, (∀ᶠ i in U, e i ∈ H i) →
      Represents U (fun i => F i (e i)) (R (germ U e)) (fun i => r i (e i))) :
    Represents U H (fun e => ∀ v ∈ fiber U F e, R e v) (fun i e => ∀ v ∈ F i e, r i e v) :=
  fun e he => (body e he).forall_mem (hf e he)

/-- The same pulled labels can be tested inside every support contained in the parent patch. -/
theorem Represents.hit (h : Represents U T C p) (hT : Bounded U T)
    (within : ∀ᶠ i in U, ∀ e ∈ H i, F i e ⊆ T i) :
    Represents U H (fun e => ∃ v ∈ fiber U F e, C v) (fun i e => ∃ v ∈ F i e, p i v) :=
  represents_bexists (FibersBounded.of_subset hT within) fun e he =>
    h.mono (within.and he |>.mono fun i hi => hi.1 (e i) hi.2)

/-! ### Star operations (definitionally the corresponding `ExpandTile` finsets) -/

namespace Stars

def internal (H : Finset E) (F : E → Finset V) (T : Finset V) : Finset E :=
  H.filter fun e => F e ⊆ T

def incident (H : Finset E) (F : E → Finset V) (T : Finset V) (v : V) : Finset E :=
  (internal H F T).filter fun e => v ∈ F e

def mixed (H : Finset E) (F : E → Finset V) (C : V → Prop) : Finset E :=
  H.filter fun e => (∃ v ∈ F e, C v) ∧ ∃ w ∈ F e, ¬C w

end Stars

theorem lift_internal (hH : Bounded U H) (hf : FibersBounded U H F) (hT : Bounded U T) :
    lift U (fun i => Stars.internal (H i) (F i) (T i)) = Stars.internal (lift U H) (fiber U F) (lift U T) :=
  Represents.lift_filter (C := fun e => fiber U F e ⊆ lift U T) (p := fun i e => F i e ⊆ T i)
    (fun e he => lift_subset_iff (hf e he) hT) hH

theorem lift_incident (hH : Bounded U H) (hf : FibersBounded U H F) (hT : Bounded U T) (v : ι → V) :
    lift U (fun i => Stars.incident (H i) (F i) (T i) (v i)) =
      Stars.incident (lift U H) (fiber U F) (lift U T) (germ U v) := by
  have hm : Represents U H (fun e => germ U v ∈ fiber U F e) (fun i e => v i ∈ F i e) :=
    fun e he => mem_lift (hf e he) v
  unfold Stars.incident; rw [← lift_internal hH hf hT]
  have hsub : ∀ᶠ i in U, Stars.internal (H i) (F i) (T i) ⊆ H i :=
    Eventually.of_forall fun _ => filter_subset ..
  exact (hm.mono hsub).lift_filter (hH.mono hsub)

/-- Transfer *mark counts*, not counts of distinct supports. No definability of `C` is required. -/
theorem represents_mixed (hc : Represents U T C p) (hT : Bounded U T)
    (within : ∀ᶠ i in U, ∀ e ∈ H i, F i e ⊆ T i) :
    Represents U H (fun e => (∃ v ∈ fiber U F e, C v) ∧ ∃ w ∈ fiber U F e, ¬C w)
      (fun i e => (∃ v ∈ F i e, p i v) ∧ ∃ w ∈ F i e, ¬p i w) :=
  (hc.hit hT within).and (hc.not.hit hT within)

theorem lift_mixed (hH : Bounded U H) (hT : Bounded U T)
    (within : ∀ᶠ i in U, ∀ e ∈ H i, F i e ⊆ T i) (hc : Represents U T C p) :
    lift U (fun i => Stars.mixed (H i) (F i) (p i)) = Stars.mixed (lift U H) (fiber U F) C :=
  (represents_mixed hc hT within).lift_filter hH

/-- Use `hc := represents_pull hT C` for any external test (e.g. both coordinates in
 a fixed seed field). The parent `T` and the labels `p` need not change with `H`. -/
theorem eventually_card_mixed (hH : Bounded U H) (hT : Bounded U T)
    (within : ∀ᶠ i in U, ∀ e ∈ H i, F i e ⊆ T i) (hc : Represents U T C p) :
    ∀ᶠ i in U, (Stars.mixed (H i) (F i) (p i)).card = (Stars.mixed (lift U H) (fiber U F) C).card :=
  (represents_mixed hc hT within).eventually_count hH

/-- For one finite target, use the *same* external field/seed labels at every local scale,
 and obtain all the counts on a single `U`-large set. No nesting is needed beyond `within`. -/
theorem eventually_card_mixed_all {J : Type*} (js : Finset J) (Hs : J → ι → Finset E)
    (hT : Bounded U T) (hHs : ∀ j ∈ js, Bounded U (Hs j))
    (within : ∀ j ∈ js, ∀ᶠ i in U, ∀ e ∈ Hs j i, F i e ⊆ T i) (C : Point U V → Prop) :
    ∀ᶠ i in U, ∀ j ∈ js, (Stars.mixed (Hs j i) (F i) (pull U T C i)).card =
      (Stars.mixed (lift U (Hs j)) (fiber U F) C).card :=
  (eventually_all_finset js).2 fun j hj => eventually_card_mixed (hHs j hj) hT (within j hj) (represents_pull hT C)

namespace Stars

def crossing (H : Finset E) (F : E → Finset V) (T A : Finset V) : Finset E :=
  (internal H F T).filter fun e => (∃ v ∈ F e, v ∈ A) ∧ ∃ w ∈ F e, w ∈ T \ A

def Expands (H : Finset E) (F : E → Finset V) (α : ℝ) (T : Finset V) : Prop :=
  ∀ A ⊆ T, α * A.card * (T \ A).card ≤ (crossing H F T A).card

private theorem crossing_eq (H : Finset E) (F : E → Finset V) (T A : Finset V) :
    crossing H F T A = mixed (internal H F T) F (· ∈ A) := by
  ext e; simp only [crossing, mixed, internal, mem_filter, Finset.mem_sdiff]
  exact and_congr_right fun he => and_congr_right fun _ =>
    ⟨fun ⟨w, hw, _, hn⟩ => ⟨w, hw, hn⟩, fun ⟨w, hw, hn⟩ => ⟨w, hw, he.2 hw, hn⟩⟩

end Stars

theorem lift_crossing (hH : Bounded U H) (hf : FibersBounded U H F) (hT : Bounded U T) (hS : Bounded U S) :
    lift U (fun i => Stars.crossing (H i) (F i) (T i) (S i)) =
      Stars.crossing (lift U H) (fiber U F) (lift U T) (lift U S) := by
  simp only [Stars.crossing_eq, ← lift_internal hH hf hT]
  have hsub : ∀ᶠ i in U, Stars.internal (H i) (F i) (T i) ⊆ H i := Eventually.of_forall fun _ => filter_subset ..
  exact lift_mixed (hH.mono hsub) hT (Eventually.of_forall fun i e he => (mem_filter.mp he).2)
    (fun x _ => mem_lift hS x)

/-- The actual expanding-component hypothesis transfers in both directions, with the
 same real expansion constant and quantification over *every* subset of the component. -/
theorem expands_iff (hH : Bounded U H) (hf : FibersBounded U H F) (hT : Bounded U T) (α : ℝ) :
    Stars.Expands (lift U H) (fiber U F) α (lift U T) ↔ ∀ᶠ i in U, Stars.Expands (H i) (F i) α (T i) := by
  apply forall_subsets_iff hT; intro A hA
  have hb := hT.mono hA
  have hd : Bounded U (fun i => T i \ A i) := hT.mono (Eventually.of_forall fun _ => sdiff_subset)
  have hc : Bounded U (fun i => Stars.crossing (H i) (F i) (T i) (A i)) :=
    hH.mono (Eventually.of_forall fun _ => (filter_subset ..).trans (filter_subset ..))
  have hd' := eventually_card hd; rw [lift_sdiff hT hb] at hd'
  have hc' := eventually_card hc; rw [lift_crossing hH hf hT hb] at hc'
  apply (eventually_const (f := (U : Filter ι))).symm.trans; apply eventually_congr
  filter_upwards [eventually_card hb, hd', hc'] with i ha hi hj
  simp only [ha, hi, hj]

end Erdos104.GermPatches
