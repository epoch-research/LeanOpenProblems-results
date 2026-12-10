import Submission.EG.Basic

/-!
# Capped Hall for lists of distinct representatives

There is one Hall item per allowed **incidence**, not per request. Assigning `(x,y)`
into a slack slot at `x` discards it; assigning it into a slot at `y` keeps it.
Thus an injection into the tagged slots enforces both degree bounds and can never
use the same incidence twice. The two sets of vertex labels need not be disjoint.
-/

namespace EG.Selector
open Finset

/-- Number of lists indexed by `S` containing `y`. -/
def incoming (S : Vs) (P : ℕ → Vs) (y : ℕ) : ℕ := (S.filter fun x => y ∈ P x).card

theorem incoming_mono {S T : Vs} {L P : ℕ → Vs} (hST : S ⊆ T)
    (hLP : ∀ x ∈ S, L x ⊆ P x) (y : ℕ) : incoming S L y ≤ incoming T P y :=
  card_le_card fun x hx => mem_filter.mpr ⟨hST (mem_filter.mp hx).1,
    hLP x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

/-- The capped Hall inequalities; entries outside `H` are irrelevant. -/
def CappedHall (U H : Vs) (P : ℕ → Vs) (q : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ S ⊆ U, ∑ x ∈ S, q x ≤ ∑ y ∈ H, min d (incoming S P y)

/-- A degree-constrained sublist assignment, extended by empty lists off `U`. -/
structure IsSelection (U H : Vs) (P : ℕ → Vs) (q : ℕ → ℕ) (d : ℕ) (L : ℕ → Vs) : Prop where
  empty_off : ∀ x ∉ U, L x = ∅
  allowed : ∀ x, L x ⊆ P x ∩ H
  card_eq : ∀ x ∈ U, (L x).card = q x
  incoming_le : ∀ y, incoming U L y ≤ d

theorem IsSelection.mono_lists {U H : Vs} {P Q L : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (h : IsSelection U H P q d L) (hPQ : ∀ x, P x ⊆ Q x) : IsSelection U H Q q d L :=
  { h with allowed := fun x => (h.allowed x).trans (inter_subset_inter (hPQ x) Subset.rfl) }

/-- The two-sided cut form: charge `d` for each vertex in `Y` and count all
allowed incidences from `S` to `H \\ Y` without a cap. -/
def CutBound (U H : Vs) (P : ℕ → Vs) (q : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ S ⊆ U, ∀ Y ⊆ H,
    ∑ x ∈ S, q x ≤ (∑ x ∈ S, ((P x ∩ H) \ Y).card) + Y.card * d

/-- The ordered incidence set, with row `R x` at each `x ∈ S`. -/
def incidences (S : Vs) (R : ℕ → Vs) : Finset (ℕ × ℕ) :=
  S.biUnion fun x => {x} ×ˢ R x

@[simp] theorem mem_incidences {p : ℕ × ℕ} {S : Vs} {R : ℕ → Vs} :
    p ∈ incidences S R ↔ p.1 ∈ S ∧ p.2 ∈ R p.1 := by
  rcases p with ⟨x,y⟩
  simp [incidences]

@[simp] theorem card_incidences (S : Vs) (R : ℕ → Vs) :
    (incidences S R).card = ∑ x ∈ S, (R x).card := by
  rw [incidences, card_biUnion]
  · simp
  · intro a _ b _ hab
    refine disjoint_left.mpr fun p ha hb => hab ?_
    exact (mem_singleton.mp (mem_product.mp ha).1).symm.trans
      (mem_singleton.mp (mem_product.mp hb).1)

theorem sum_incoming (S H : Vs) (P : ℕ → Vs) :
    ∑ y ∈ H, incoming S P y = ∑ x ∈ S, (P x ∩ H).card := by
  simpa only [incoming, bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, inter_comm H]
    using (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := H) (fun x y => y ∈ P x)).symm

theorem CappedHall.cutBound {U H : Vs} {P : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (h : CappedHall U H P q d) : CutBound U H P q d := by
  intro S hS Y hY
  calc
    _ ≤ ∑ y ∈ H, min d (incoming S P y) := h S hS
    _ = (∑ y ∈ H \ Y, min d (incoming S P y)) + ∑ y ∈ Y, min d (incoming S P y) :=
      (sum_sdiff hY).symm
    _ ≤ (∑ y ∈ H \ Y, incoming S P y) + ∑ _y ∈ Y, d :=
      add_le_add (sum_le_sum fun _ _ => min_le_right ..) (sum_le_sum fun _ _ => min_le_left ..)
    _ = _ := by simp only [sum_incoming, inter_sdiff_assoc, sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Finite Hall on a finset domain, with a total choice function injective on that domain. -/
private theorem hall_on {α β : Type*} [DecidableEq β] [Inhabited β]
    (I : Finset α) (N : α → Finset β) (h : ∀ A ⊆ I, A.card ≤ (A.biUnion N).card) :
    ∃ f : α → β, Set.InjOn f I ∧ ∀ i ∈ I, f i ∈ N i := by
  classical
  obtain ⟨g, hgi, hgm⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun a : I => N a)).mp
    (fun A => by
      have hs : A.image Subtype.val ⊆ I := image_subset_iff.mpr fun a _ => a.property
      simpa only [image_biUnion, card_image_of_injective _ Subtype.val_injective] using h _ hs)
  refine ⟨fun i => if hi : i ∈ I then g ⟨i, hi⟩ else default, ?_, ?_⟩
  · intro i hi j hj he
    simp only [mem_coe] at hi hj
    simp only [dif_pos hi, dif_pos hj] at he
    exact congrArg Subtype.val (hgi he)
  · intro i hi
    simpa only [dif_pos hi] using hgm ⟨i, hi⟩

private def slots (i n : ℕ) : Finset (ℕ × ℕ) := {i} ×ˢ range n

@[simp] private theorem card_slots (i n : ℕ) : (slots i n).card = n := by simp [slots]

/-- For items `A`, all the discard slots at its row labels and all the keep slots
at its column labels are available. -/
private theorem card_slot_union (A : Finset (ℕ × ℕ)) (slack : ℕ → ℕ) (d : ℕ) :
    (A.biUnion fun p => (slots p.1 (slack p.1)).disjSum (slots p.2 d)).card =
      (∑ x ∈ A.image Prod.fst, slack x) + (A.image Prod.snd).card * d := by
  have he : (A.biUnion fun p => (slots p.1 (slack p.1)).disjSum (slots p.2 d)) =
      (incidences (A.image Prod.fst) (fun x => range (slack x))).disjSum
        (incidences (A.image Prod.snd) (fun _ => range d)) := by
    ext (u | v) <;>
      simp only [incidences, slots, image_biUnion, mem_biUnion, inl_mem_disjSum, inr_mem_disjSum]
  simp [he]

/-- Apply Hall to all the allowed incidences. A cut pays for the demands using
outside incidences plus column slots; the remaining incidences fit in the row slack. -/
theorem exists_of_cutBound {U H : Vs} {P : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (hcut : CutBound U H P q d) : ∃ L, IsSelection U H P q d L := by
  classical
  let R (x : ℕ) := P x ∩ H
  let I := incidences U R
  let slack (x : ℕ) := (R x).card - q x
  let N (p : ℕ × ℕ) := (slots p.1 (slack p.1)).disjSum (slots p.2 d)
  have hq (x : ℕ) (hx : x ∈ U) : q x ≤ (R x).card := by
    simpa [R] using hcut {x} (singleton_subset_iff.mpr hx) ∅ (empty_subset _)
  have hall (A) (hA : A ⊆ I) : A.card ≤ (A.biUnion N).card := by
    let S := A.image Prod.fst
    let Y := A.image Prod.snd
    have hS : S ⊆ U := image_subset_iff.mpr fun p hp => (mem_incidences.mp (hA hp)).1
    have hY : Y ⊆ H := image_subset_iff.mpr fun p hp =>
      (mem_inter.mp (mem_incidences.mp (hA hp)).2).2
    have hin : A.card ≤ ∑ x ∈ S, (R x ∩ Y).card := by
      rw [← card_incidences]
      exact card_le_card fun p hp => mem_incidences.mpr ⟨mem_image_of_mem _ hp,
        mem_inter.mpr ⟨(mem_incidences.mp (hA hp)).2, mem_image_of_mem _ hp⟩⟩
    have hparts : (∑ x ∈ S, (R x ∩ Y).card) + (∑ x ∈ S, (R x \ Y).card) =
        ∑ x ∈ S, (R x).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => card_inter_add_card_sdiff ..
    have hslack : (∑ x ∈ S, slack x) + ∑ x ∈ S, q x = ∑ x ∈ S, (R x).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hq x (hS hx))
    have hpay : ∑ x ∈ S, q x ≤ (∑ x ∈ S, (R x \ Y).card) + Y.card * d := hcut S hS Y hY
    rw [show (A.biUnion N).card = (∑ x ∈ S, slack x) + Y.card * d from card_slot_union A slack d]
    omega
  obtain ⟨f, hinj, hf⟩ := hall_on I N hall
  let keep (x y : ℕ) := f (x,y) ∈ (∅ : Finset (ℕ × ℕ)).disjSum (slots y d)
  have drop {x y : ℕ} (hx : x ∈ U) (hy : y ∈ R x) (h : ¬ keep x y) :
      f (x,y) ∈ (slots x (slack x)).disjSum (∅ : Finset (ℕ × ℕ)) := by
    rcases mem_disjSum.mp (hf (x,y) (mem_incidences.mpr ⟨hx,hy⟩)) with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
    · rw [← he]; exact inl_mem_disjSum.mpr ha
    · exact (h (show keep x y by dsimp [keep]; rw [← he]; exact inr_mem_disjSum.mpr hb)).elim
  have enough (x : ℕ) (hx : x ∈ U) : q x ≤ ((R x).filter (keep x)).card := by
    have hd : ((R x).filter fun y => ¬ keep x y).card ≤ slack x := calc
      _ ≤ ((slots x (slack x)).disjSum (∅ : Finset (ℕ × ℕ))).card := by
        apply card_le_card_of_injOn (fun y => f (x,y))
        · intro y hy; exact drop hx (mem_filter.mp hy).1 (mem_filter.mp hy).2
        · intro y hy z hz he
          exact congrArg Prod.snd (hinj (mem_incidences.mpr ⟨hx,(mem_filter.mp hy).1⟩)
            (mem_incidences.mpr ⟨hx,(mem_filter.mp hz).1⟩) he)
      _ = _ := by simp
    have := card_filter_add_card_filter_not (s := R x) (keep x)
    have := hq x hx
    dsimp only [slack] at hd
    omega
  have hL (x : ℕ) : ∃ l ⊆ (R x).filter (keep x), l.card = if x ∈ U then q x else 0 := by
    apply exists_subset_card_eq
    split_ifs with hx
    · exact enough x hx
    · exact Nat.zero_le _
  choose L hsub hcard using hL
  refine ⟨L, ⟨fun x hx => card_eq_zero.mp (by simpa [hx] using hcard x),
    fun x => (hsub x).trans (filter_subset ..), fun x hx => by simpa [hx] using hcard x, ?_⟩⟩
  intro y
  calc
    _ ≤ ((∅ : Finset (ℕ × ℕ)).disjSum (slots y d)).card := by
      apply card_le_card_of_injOn (fun x => f (x,y))
      · intro x hx; exact (mem_filter.mp (hsub x (mem_filter.mp hx).2)).2
      · intro x hx z hz he
        have hm (a : ℕ) (ha : a ∈ U.filter fun i => y ∈ L i) : (a,y) ∈ I :=
          mem_incidences.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp (hsub a (mem_filter.mp ha).2)).1⟩
        exact congrArg Prod.fst (hinj (hm x hx) (hm z hz) he)
    _ = _ := by simp

/-- The sufficient direction of capped Hall. -/
theorem exists_of_cappedHall {U H : Vs} {P : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (h : CappedHall U H P q d) : ∃ L, IsSelection U H P q d L := exists_of_cutBound h.cutBound

/-- The cut test is also necessary, by double counting the selected incidences. -/
theorem IsSelection.cappedHall {U H : Vs} {P L : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (h : IsSelection U H P q d L) : CappedHall U H P q d := by
  intro S hS
  calc
    ∑ x ∈ S, q x = ∑ x ∈ S, (L x ∩ H).card := by
      refine sum_congr rfl fun x hx => ?_
      rw [inter_eq_left.mpr ((h.allowed x).trans inter_subset_right), h.card_eq x (hS hx)]
    _ = ∑ y ∈ H, incoming S L y := (sum_incoming ..).symm
    _ ≤ _ := by
      apply sum_le_sum; intro y _
      exact le_min ((card_le_card (filter_subset_filter _ hS)).trans (h.incoming_le y))
        (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
          (mem_inter.mp (h.allowed x (mem_filter.mp hx).2)).1⟩)

/-- Bipartite b-matching criterion with unit middle edges and uniform right cap. -/
theorem cappedHall_iff {U H : Vs} {P : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ} :
    CappedHall U H P q d ↔ ∃ L, IsSelection U H P q d L :=
  ⟨exists_of_cappedHall, fun ⟨_, h⟩ => h.cappedHall⟩

end EG.Selector
