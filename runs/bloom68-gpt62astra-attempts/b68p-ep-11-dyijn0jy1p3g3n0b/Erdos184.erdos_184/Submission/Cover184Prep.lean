import Submission.Cover184Words

/-! # Preparing balanced slot requests

At an outside vertex, pair its neighbors arbitrarily, spending at most one odd
edge. Independently for each ordered pair type, alternate between supplying the
pair and requesting it. The requested pairs have disjoint endpoints; thread
those endpoints into *one* cyclic word. Its intervening bridge slots have the
very same types as paths we supply through this outside vertex. Thus bridges
do not change the type balance.
-/

namespace EG184.CoverPacking

variable {V : Type*}

/-- `R` records which types have supplied one more pair than they requested. -/
private theorem pair_off (A : Finset V) (R : Finset (V × V)) (hR : R ⊆ A ×ˢ A)
    (l : List V) (hA : ∀ x ∈ l, x ∈ A) :
    ∃ (pos neg : List (V × V)) (odd : Multiset V) (R' : Finset (V × V)),
      (l : Multiset V) = (tips pos : Multiset V) + (tips neg : Multiset V) + odd ∧
      odd.card ≤ 1 ∧ R.val + (pos : Multiset (V × V)) = R'.val + (neg : Multiset (V × V)) ∧ R' ⊆ A ×ˢ A := by
  classical
  match l with
  | [] => exact ⟨[], [], 0, R, by simp [tips], by simp, rfl, hR⟩
  | [x] => exact ⟨[], [], {x}, R, by simp [tips], by simp, rfl, hR⟩
  | x :: y :: xs =>
    simp only [List.forall_mem_cons] at hA
    obtain ⟨p, q, h, S, he, hh, hb, hS⟩ := pair_off A R hR xs hA.2.2
    by_cases hm : (x,y) ∈ S
    · refine ⟨p, (x,y)::q, h, S.erase (x,y), ?_, hh, ?_, (Finset.erase_subset ..).trans hS⟩
      · simpa only [tips, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add] using
          congrArg (fun m => x ::ₘ y ::ₘ m) he
      · rw [hb, Finset.erase_val, ← Multiset.cons_coe, Multiset.add_cons,
          ← Multiset.cons_add, Multiset.cons_erase hm]
    · refine ⟨(x,y)::p, q, h, insert (x,y) S, ?_, hh, ?_,
        Finset.insert_subset (Finset.mem_product.mpr ⟨hA.1, hA.2.1⟩) hS⟩
      · simpa only [tips, ← Multiset.cons_coe, Multiset.cons_add] using
          congrArg (fun m => x ::ₘ y ::ₘ m) he
      · rw [Finset.insert_val_of_notMem hm, ← Multiset.cons_coe, Multiset.add_cons,
          Multiset.cons_add, hb]

private def bridges (r : V) : List (V × V) → List (V × V)
  | [] => []
  | p :: ps => (p.2, (tips ps).headD r) :: bridges r ps

private theorem chain_pairs (r : V) (ps : List (V × V)) :
    (chain r (tips ps) : Multiset (V × V)) = (ps : Multiset (V × V)) + (bridges r ps : Multiset (V × V)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [tips, chain, bridges, List.headD_cons, ← Multiset.cons_coe, ih,
      Multiset.cons_add, Multiset.add_cons]
    exact Multiset.cons_swap ..

private theorem bridge_ends (r : V) (ps : List (V × V)) :
    (tips (bridges r ps) : Multiset V) + {(tips ps).headD r} = (tips ps : Multiset V) + {r} := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [bridges, tips, List.headD_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
    calc _ = {p.1} + {p.2} + ((tips (bridges r ps) : Multiset V) + {(tips ps).headD r}) := by ac_rfl
         _ = _ := by rw [ih]; ac_rfl

/-- The extra slots close the word; their endpoints consume precisely the
star edges at all the requested pairs' endpoints. -/
private theorem close_pairs (q : List (V × V)) : ∃ b : List (V × V),
    (slots (tips q) : Multiset (V × V)) = (q : Multiset (V × V)) + (b : Multiset (V × V)) ∧
    (tips b : Multiset V) = (tips q : Multiset V) := by
  cases q with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p ps =>
    refine ⟨bridges p.1 (p::ps), chain_pairs p.1 (p::ps), add_right_cancel (b := {p.1}) ?_⟩
    exact bridge_ends p.1 (p::ps)

private abbrev paint (z : V) (l : List (V × V)) : Multiset (Token V) :=
  (l : Multiset (V × V)).map (fun p => (p, some z))

private theorem paint_foot (z : V) (l : List (V × V)) : tracks (paint z l) = star z (tips l) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [tips, ← Multiset.cons_coe, paint, Multiset.map_cons, tracks, Multiset.cons_bind,
      track, star] at ih ⊢
    rw [ih, ← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]

private theorem paint_keys (z : V) (l : List (V × V)) : keys (paint z l) = (l : Multiset (V × V)) := by
  rw [keys, paint, Multiset.map_map]; exact Multiset.map_id _

/-- A type ledger, a target family, and actual two-edge paths. `loss` is spent
as single edges. No multiplicity can be lost in `total`. -/
structure Prep (A B : Finset V) (E : Finset (Sym2 V)) where
  Q : Multiset (List V)
  P : Multiset (Token V)
  loss : Multiset (Sym2 V)
  R : Finset (V × V)
  total : tracks P + loss = E.val
  balance : keys P = demand Q + R.val
  real : ∀ t ∈ P, ∃ z, t.2 = some z ∧ z ∉ A
  patterns : ∀ l ∈ Q, Pattern A l
  types : R ⊆ A ×ˢ A
  nQ : Q.card ≤ B.card
  nloss : loss.card ≤ B.card + A.card ^ 2

open scoped Classical in
private theorem add_row {A B : Finset V} {E H : Finset (Sym2 V)} (d : Prep A B H) {z : V}
    (hz : z ∉ A) (hzB : z ∉ B) (S : Finset V) (hS : S ⊆ A)
    (he : H.val + star z S.val = E.val) : Nonempty (Prep A (insert z B) E) := by
  classical
  obtain ⟨p,q,o,R',hs,ho,hb,ht⟩ := pair_off A d.R d.types S.toList
    (fun x hx => hS (Finset.mem_toList.mp hx))
  rw [Finset.coe_toList] at hs
  obtain ⟨b, hslots, hends⟩ := close_pairs q
  have hsub : (tips q : Multiset V) ≤ S.val := by rw [hs]; exact le_add_self.trans le_self_add
  have hpat : Pattern A (tips q) := ⟨Multiset.coe_nodup.mp (Multiset.nodup_of_le hsub S.nodup),
    fun x hx => hS (Multiset.mem_of_le hsub hx), by cases q <;> simp [tips]⟩
  refine ⟨⟨tips q ::ₘ d.Q, d.P + paint z p + paint z b, d.loss + star z o, R', ?_, ?_, ?_,
    by simpa only [Multiset.forall_mem_cons] using And.intro hpat d.patterns, ht, ?_, ?_⟩⟩
  · simp only [tracks, Multiset.add_bind]
    change tracks d.P + tracks (paint z p) + tracks (paint z b) + _ = _
    rw [← he, ← d.total, hs, paint_foot, paint_foot, hends]
    simp only [star, Multiset.map_add]; ac_rfl
  · simp only [keys, Multiset.map_add, paint_keys, demand, Multiset.cons_bind]
    change keys d.P + _ + _ = _
    rw [d.balance, hslots]
    calc _ = demand d.Q + (d.R.val + (p : Multiset (V × V))) + (b : Multiset (V × V)) := by ac_rfl
         _ = _ := by rw [hb]; unfold demand; ac_rfl
  · intro t hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · rcases Multiset.mem_add.mp hm with hm | hm
      · exact d.real t hm
      · obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hm; exact ⟨z, rfl, hz⟩
    · obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hm; exact ⟨z, rfl, hz⟩
  · simpa only [Multiset.card_cons, Finset.card_insert_of_notMem hzB] using Nat.succ_le_succ d.nQ
  · simp only [Multiset.card_add, star, Multiset.card_map, Finset.card_insert_of_notMem hzB]
    have := d.nloss; omega

/-- Separate the whole star at `z ∉ A` in one exact multiset identity. -/
private theorem split_star (E : Finset (Sym2 V)) (A : Finset V) (z : V) (hz : z ∉ A)
    (hc : ∀ e ∈ E, ∃ x ∈ e, x ∈ A) :
    open scoped Classical in
    (E.filter (z ∉ ·)).val + star z (A.filter (fun x => s(z,x) ∈ E)).val = E.val := by
  classical
  let f : V ↪ Sym2 V := ⟨fun x => s(z,x), fun _ _ h => Sym2.congr_right.mp h⟩
  have hid : (A.filter (fun x => s(z,x) ∈ E)).map f = E.filter (z ∈ ·) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, h⟩, rfl⟩; exact ⟨h, Sym2.mem_mk_left ..⟩
    · rintro ⟨hE, hze⟩
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hze
      obtain ⟨y, hy, hya⟩ := hc _ hE
      refine ⟨x, ⟨?_, hE⟩, rfl⟩
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · contradiction
      · exact hya
  have hv := congrArg Finset.val hid
  rw [Finset.map_val] at hv
  rw [show star z (A.filter (fun x => s(z,x) ∈ E)).val = _ from hv, add_comm]
  exact Multiset.filter_add_not _ _

/-- All edges left after deleting the outside stars have both endpoints in `A`. -/
private theorem internal_card {A : Finset V} {E : Finset (Sym2 V)}
    (hs : ∀ e ∈ E, ∀ x ∈ e, x ∈ A) : E.card ≤ A.card ^ 2 := by
  classical
  have hle : E ⊆ (A ×ˢ A).image (fun p => s(p.1,p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
        ⟨hs _ he _ (Sym2.mem_mk_left ..), hs _ he _ (Sym2.mem_mk_right ..)⟩, rfl⟩
  simpa only [Finset.card_product, pow_two] using (Finset.card_le_card hle).trans Finset.card_image_le

theorem prepare (A B : Finset V) (E : Finset (Sym2 V)) (hBA : Disjoint B A)
    (hs : ∀ e ∈ E, ∀ x ∈ e, x ∈ A ∨ x ∈ B) (hc : ∀ e ∈ E, ∃ x ∈ e, x ∈ A) :
    Nonempty (Prep A B E) := by
  classical
  induction B using Finset.induction_on generalizing E with
  | empty =>
    have h := internal_card (A := A) (E := E) (by simpa using hs)
    exact ⟨⟨0, 0, E.val, ∅, zero_add _, rfl, by simp, by simp, by simp, by simp, by simpa using h⟩⟩
  | insert z B hz ih =>
    obtain ⟨hzA,hBA⟩ := Finset.disjoint_insert_left.mp hBA
    let H := E.filter (z ∉ ·)
    have hsub := Finset.filter_subset (z ∉ ·) E
    obtain ⟨d⟩ := ih H hBA (by
      intro e he x hx
      rcases hs e (hsub he) x hx with h | h
      · exact Or.inl h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ((Finset.mem_filter.mp he).2 hx).elim
      · exact Or.inr h) (fun e he => hc e (hsub he))
    exact add_row d hzA hz _ (Finset.filter_subset _ _) (split_star E A z hzA hc)

end EG184.CoverPacking
