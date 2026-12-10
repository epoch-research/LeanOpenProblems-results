import Submission.EarExtract

/-!
# The edge and incidence ledgers for poor-edge batching

A label is an actual high vertex together with an actual partition block. Each mixed edge has
exactly one such label (the block of its *low* endpoint), independent of the orientation of the
edge. All equalities of edge ledgers below are equalities of **multisets**.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

/-- Double count the incidences at vertices above the threshold. No simplicity assumption is
needed: even a diagonal unordered pair contains at most two distinct vertices. -/
theorem poorHigh_card (S : Finset V) (E0 : Finset (Sym2 V)) (R : ℕ) :
    (S.filter (fun x => R < (E0.filter (x ∈ ·)).card)).card * (R + 1) ≤ 2 * E0.card := by
  let H := S.filter (fun x => R < (E0.filter (x ∈ ·)).card)
  rw [Nat.mul_comm 2]
  apply card_mul_le_card_mul (s := H) (t := E0) (fun x e => x ∈ e)
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro e _
    have h : H.bipartiteBelow (fun (x : V) (e : Sym2 V) => x ∈ e) e ⊆ e.toFinset :=
      fun _ hx => Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
    exact (card_le_card h).trans (by rw [Sym2.card_toFinset]; split <;> decide)

namespace PoorSplit
open EarExtract
variable {S : Finset V}

/-- Edges with both endpoints in a specified set. -/
def inside (E : Finset (Sym2 V)) (D : Finset V) := E ∩ D.sym2

/-- Original edges left after removing the two same-role families. -/
def mixed (S H : Finset V) (E : Finset (Sym2 V)) := E \ (inside E H ∪ inside E (S \ H))

theorem inside_subset (E : Finset (Sym2 V)) (D : Finset V) : inside E D ⊆ E := inter_subset_left

theorem inside_ends {E : Finset (Sym2 V)} {D : Finset V} {e : Sym2 V} (h : e ∈ inside E D) :
    ∀ x ∈ e, x ∈ D := mem_sym2_iff.mp (mem_inter.mp h).2

theorem inside_card (E : Finset (Sym2 V)) (D : Finset V) : (inside E D).card ≤ D.card ^ 2 := by
  calc
    (inside E D).card ≤ D.sym2.card := card_le_card inter_subset_right
    _ ≤ D.card ^ 2 := by rw [sym2_eq_image, pow_two, ← card_product]; exact card_image_le

/-- HH + LL + HL accounts for all original edges without overlap. -/
theorem ledger (S H : Finset V) (E : Finset (Sym2 V)) :
    (inside E H).val + (inside E (S \ H)).val + (mixed S H E).val = E.val := by
  let A := inside E H
  let B := inside E (S \ H)
  have hd : Disjoint A B := disjoint_left.mpr fun e ha hb =>
    (mem_sdiff.mp (inside_ends hb _ (Sym2.out_fst_mem e))).2 (inside_ends ha _ (Sym2.out_fst_mem e))
  have hs : A ∪ B ⊆ E := union_subset (inside_subset ..) (inside_subset ..)
  have hd' : Disjoint (A.disjUnion B hd) (mixed S H E) := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₂).2 (mem_union.mpr (mem_disjUnion.mp h₁))
  exact congrArg Finset.val (show (A.disjUnion B hd).disjUnion (mixed S H E) hd' = E by
    simpa only [disjUnion_eq_union, mixed, A, B] using union_sdiff_of_subset hs)

/-- A physical hub can occur in many labels; fixing the low block fixes the label at this hub. -/
abbrev Label (P : Finpartition S) (H : Finset V) := ↥H × ↥P.parts

def hub {P : Finpartition S} {H : Finset V} (q : Label P H) : V := q.1.val

def ports (P : Finpartition S) (H : Finset V) (E : Finset (Sym2 V)) (q : Label P H) : Finset V :=
  q.2.val.filter fun x => x ∉ H ∧ s(hub q, x) ∈ E

theorem ports_low {P : Finpartition S} {H : Finset V} {E : Finset (Sym2 V)} (q : Label P H) :
    ports P H E q ⊆ S \ H := by
  intro x hx
  obtain ⟨hc, hl, _⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨P.subset q.2.property hc, hl⟩

theorem hub_not_port {P : Finpartition S} {H : Finset V} {E : Finset (Sym2 V)} (q : Label P H) :
    hub q ∉ ports P H E q := fun hx => (mem_filter.mp hx).2.1 q.1.property

/-- Identifying labeled spokes with the mixed part of the original edge set. Injectivity uses
both the distinct roles of the two endpoints and the uniqueness of the low endpoint's block. -/
theorem spokes_eq_mixed (P : Finpartition S) (H : Finset V) (E : Finset (Sym2 V)) (hOn : On S E) :
    spokes univ hub (ports P H E) = (mixed S H E).val := by
  let N := ports P H E
  let I : Finset (Label P H) := univ
  let f : ((_ : Label P H) × V) → Sym2 V := fun p => s(hub p.1, p.2)
  have hinj : Set.InjOn f (I.sigma N) := by
    rintro ⟨⟨h, i⟩, x⟩ hx ⟨⟨k, d⟩, y⟩ hy he
    obtain ⟨hxi, _, _⟩ := mem_filter.mp (mem_sigma.mp hx).2
    obtain ⟨hyd, hyn, _⟩ := mem_filter.mp (mem_sigma.mp hy).2
    change s(h.val, x) = s(k.val, y) at he
    rcases Sym2.eq_iff.mp he with ⟨eh, rfl⟩ | ⟨eh, _⟩
    · obtain rfl : h = k := Subtype.ext eh
      obtain rfl : i = d := Subtype.ext (P.eq_of_mem_parts i.property d.property hxi hyd)
      rfl
    · exact (hyn (eh ▸ h.property)).elim
  rw [spokes_eq_image_val I hub N hinj]
  apply congrArg Finset.val
  have repr {h x : V} (hh : h ∈ H) (hl : x ∉ H) (he : s(h, x) ∈ E) :
      s(h, x) ∈ (I.sigma N).image f := by
    have hx := (hOn _ he).2 x (Sym2.mem_mk_right ..)
    let q : Label P H := (⟨h, hh⟩, ⟨P.part x, P.part_mem.mpr hx⟩)
    exact mem_image.mpr ⟨⟨q, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨P.mem_part hx, hl, he⟩⟩, rfl⟩
  ext e
  constructor
  · rintro hm
    obtain ⟨⟨q, x⟩, hx, rfl⟩ := mem_image.mp hm
    obtain ⟨_, hn, he⟩ := mem_filter.mp (mem_sigma.mp hx).2
    exact mem_sdiff.mpr ⟨he, fun hu => (mem_union.mp hu).elim
      (fun hh => hn (inside_ends hh _ (Sym2.mem_mk_right ..)))
      (fun ll => (mem_sdiff.mp (inside_ends ll _ (Sym2.mem_mk_left ..))).2 q.1.property)⟩
  · refine e.ind fun a b => ?_
    intro hm
    obtain ⟨he, hn⟩ := mem_sdiff.mp hm
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
    · exact (hn (mem_union_left _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr ⟨ha, hb⟩⟩))).elim
    · exact repr ha hb he
    · rw [Sym2.eq_swap] at he ⊢
      exact repr hb ha he
    · have h₁ := (hOn _ he).2 a (Sym2.mem_mk_left ..)
      have h₂ := (hOn _ he).2 b (Sym2.mem_mk_right ..)
      exact (hn (mem_union_right _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
        ⟨mem_sdiff.mpr ⟨h₁, ha⟩, mem_sdiff.mpr ⟨h₂, hb⟩⟩⟩))).elim

/-- The joint endpoint budget. A low-low endpoint consumes one incident LL edge, and an HL
endpoint consumes one incident mixed edge. Unpaired spokes only decrease the latter charge. -/
theorem joint_count (P : Finpartition S) (H : Finset V) (E : Finset (Sym2 V)) {R : ℕ}
    (hOn : On S E) (hR : ∀ x ∈ S \ H, (E.filter (x ∈ ·)).card ≤ R) (x : V) :
    ((inside E (S \ H)).filter (x ∈ ·)).card +
      endCount (indices univ (ports P H E)) (ear hub (ports P H E)) x ≤ R := by
  let I : Finset (Label P H) := univ
  let N := ports P H E
  have hEnd := endCount_le I hub N x
  by_cases hx : x ∈ S \ H
  · have hCar := carriers_le_incidence (spokes_eq_mixed P H E hOn).le x
    have hs := congrArg (fun m : Multiset (Sym2 V) => (m.filter (x ∈ ·)).card) (ledger S H E)
    simp only [Multiset.filter_add, Multiset.card_add] at hs
    change ((inside E H).filter (x ∈ ·)).card + ((inside E (S \ H)).filter (x ∈ ·)).card +
      ((mixed S H E).filter (x ∈ ·)).card = (E.filter (x ∈ ·)).card at hs
    exact ((Nat.add_le_add_left (hEnd.trans hCar) _).trans (by omega)).trans (hR x hx)
  · have h₁ : (inside E (S \ H)).filter (x ∈ ·) = ∅ := filter_eq_empty_iff.mpr fun _ he hx' =>
      hx (inside_ends he _ hx')
    have h₂ : (I.filter fun q => x ∈ N q) = ∅ := filter_eq_empty_iff.mpr fun q _ h =>
      hx (ports_low q h)
    rw [h₂, card_empty] at hEnd
    simpa only [h₁, card_empty, zero_add] using hEnd.trans (Nat.zero_le _)

end PoorSplit
end EG
