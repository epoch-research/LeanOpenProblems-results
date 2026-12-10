import Submission.Find184Chain

/-! # Port channels and halts on a simple core chain

Build the suffix first, leaving its initial entry unspecified. Its exterior
middles are then known before selecting the preceding channel. Changing the
entry of the first halt of the suffix does not change any of these middles.
-/

namespace EG184.Routing.FindJourney

variable {V I : Type*}

private structure PortLink (B blocked : Batch I V) (lab : V → Label) (c : Col)
    (ij : I × I) (p : List V) : Prop where
  mem : p ∈ B ij
  fresh : p ∉ blocked ij
  colored : ∀ x ∈ p, lab x = (c,false)

/-- The first projection of the link tags reads the halt indices, except for
that of the final halt, which has no outgoing link. -/
private theorem sources (r : List (Halt I V)) :
    (taggedLinks r).map (fun z ↦ z.1.1) = (r.map Halt.idx).dropLast := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    cases r with
    | nil => rfl
    | cons k r => exact congrArg (h.idx :: ·) ih

private theorem tags_nodup {r : List (Halt I V)} (hn : (r.map Halt.idx).Nodup) :
    ((taggedLinks r).map Prod.fst).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [List.map_map]
  change ((taggedLinks r).map (fun z ↦ z.1.1)).Nodup
  rw [sources]
  exact List.Nodup.sublist (List.dropLast_sublist _) hn

private theorem mids_cons (h : Halt I V) (r : List (Halt I V)) :
    (h :: r).filterMap Halt.middle = h.middle.toList ++ r.filterMap Halt.middle := by
  rw [List.filterMap_cons]
  cases h.middle <;> rfl

variable [Fintype I] {C : I → Finset V} {E : Finset (Sym2 V)} {U bad : Finset V}
  {B blocked : Batch I V} {s : ℕ} {lab : V → Label} {c : Col}

/-- Exclude all blocked words as well as every word touching a specified
set `S`. Only the latter exclusion uses the per-vertex packing cap. -/
private theorem choose_link (pack : Packed C E U B bad s) (ports : Ports B lab U.card)
    (hb : ∀ ij, (blocked ij).card ≤ 3 * U.card) (budget : Fintype.card I * s^778 < U.card)
    {i j : I} (hij : Full B U.card i j) (S : Finset V) (hS : S.card ≤ Fintype.card I) (c : Col) :
    ∃ (a b : V) (m : Option V), a ∈ C i ∧ b ∈ C j ∧
      (∀ z ∈ m, z ∉ scope C ∧ z ∉ S) ∧ PortLink B blocked lab c (i,j) (a :: (m.toList ++ [b])) := by
  classical
  let hit (x : V) := (B (i,j)).filter (fun p ↦ x ∈ p)
  let forbidden := blocked (i,j) ∪ S.biUnion hit
  let choices := (B (i,j)).filter (fun p ↦ ∀ x ∈ p, lab x = (c,false))
  have hhit : (S.biUnion hit).card < U.card := calc
    _ ≤ S.card * s^778 := Finset.card_biUnion_le_card_mul _ _ _ (fun x _ ↦ pack.cap (i,j) x)
    _ ≤ Fintype.card I * s^778 := Nat.mul_le_mul_right _ hS
    _ < U.card := budget
  have hlt : forbidden.card < choices.card := calc
    _ ≤ (blocked (i,j)).card + (S.biUnion hit).card := Finset.card_union_le ..
    _ < 4 * U.card := by have := hb (i,j); omega
    _ ≤ choices.card := ports (i,j) hij c
  obtain ⟨p, hp, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hpB, hcol⟩ := Finset.mem_filter.mp hp
  have hav : PortLink B blocked lab c (i,j) p :=
    ⟨hpB, fun h ↦ hf (Finset.mem_union_left _ h), hcol⟩
  have avoid (x : V) (hx : x ∈ p) (hxS : x ∈ S) : False :=
    hf (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hpB, hx⟩⟩))
  obtain ⟨_, a, ha, b, hb', rfl | ⟨z, hz, rfl⟩⟩ := (pack.valid _ _ hpB).1
  · exact ⟨a, b, none, ha, hb', by simp, hav⟩
  · exact ⟨a, b, some z, ha, hb', by simpa using And.intro hz (avoid z (by simp)), hav⟩

/-- Suffix invariants independent of the original main path. The link
certificates include their packing membership, freshness, and port colors. -/
private structure Certified (C : I → Finset V) (B blocked : Batch I V) (lab : V → Label)
    (c : Col) (y : V) (r : List (Halt I V)) : Prop where
  finish : (r.map Halt.exit).getLast? = some y
  in_core : ∀ h ∈ r, h.enter ∈ C h.idx ∧ h.exit ∈ C h.idx
  nonroute : ∀ h ∈ r, lab h.enter ≠ (c,true) ∧ lab h.exit ≠ (c,true)
  outside : ∀ z ∈ r.filterMap Halt.middle, z ∉ scope C
  middles : (r.filterMap Halt.middle).Nodup
  links : ∀ z ∈ taggedLinks r, PortLink B blocked lab c z.1 z.2

private theorem Certified.prepend {h k : Halt I V} {r : List (Halt I V)} {y : V}
    (t : Certified C B blocked lab c y (k :: r)) (hc : h.enter ∈ C h.idx ∧ h.exit ∈ C h.idx)
    (hn : lab h.enter ≠ (c,true) ∧ lab h.exit ≠ (c,true))
    (hm : ∀ z ∈ h.middle, z ∉ scope C ∧ z ∉ (k :: r).filterMap Halt.middle)
    (hl : PortLink B blocked lab c (h.idx,k.idx) (linkOf h k)) :
    Certified C B blocked lab c y (h :: k :: r) := by
  refine ⟨List.getLast?_cons_cons.trans t.finish, List.forall_mem_cons.mpr ⟨hc, t.in_core⟩,
    List.forall_mem_cons.mpr ⟨hn, t.nonroute⟩, ?_, ?_, List.forall_mem_cons.mpr ⟨hl, t.links⟩⟩
  · rw [mids_cons]
    exact List.forall_mem_append.mpr ⟨fun z hz ↦ (hm z (Option.mem_toList.mp hz)).1, t.outside⟩
  · rw [mids_cons]
    refine List.nodup_append'.mpr ⟨?_, t.middles, fun _ hz ↦ (hm _ (Option.mem_toList.mp hz)).2⟩
    cases h.middle <;> simp

/-- Leave just the first `enter` open. This allows the incoming port to be
chosen *after* the rest of the itinerary, with no condition that it differ
from the exit of the same core. -/
private theorem build (pack : Packed C E U B bad s) (ports : Ports B lab U.card)
    (hb : ∀ ij, (blocked ij).card ≤ 3 * U.card) (budget : Fintype.card I * s^778 < U.card)
    {j : I} {y : V} (hy : y ∈ C j) (hny : lab y ≠ (c,true)) {i : I} (t : List I)
    (hd : (i :: t).Nodup) (hc : (i :: t).IsChain (Full B U.card)) (hl : (i :: t).getLast? = some j) :
    ∃ (u : V) (m : Option V) (r : List (Halt I V)), r.map Halt.idx = t ∧ ∀ x ∈ C i, lab x ≠ (c,true) →
      Certified C B blocked lab c y (⟨i,x,u,m⟩ :: r) := by
  classical
  induction t generalizing i with
  | nil =>
    obtain rfl : i = j := Option.some.inj hl
    refine ⟨y, none, [], rfl, fun x hx hnx ↦ ⟨rfl, ?_, ?_, by simp, by simp, by simp [taggedLinks]⟩⟩
    · exact List.forall_mem_singleton.mpr ⟨hx, hy⟩
    · exact List.forall_mem_singleton.mpr ⟨hnx, hny⟩
  | cons k t ih =>
    have htail := (List.nodup_cons.mp hd).2
    obtain ⟨u, q, r, hr, tail⟩ := ih htail hc.tail (List.getLast?_cons_cons.symm.trans hl)
    let S := (q.toList ++ r.filterMap Halt.middle).toFinset
    have hS : S.card ≤ Fintype.card I := calc
      _ ≤ (q.toList ++ r.filterMap Halt.middle).length := List.toFinset_card_le _
      _ ≤ (k :: t).length := by
        have hq : q.toList.length ≤ 1 := by cases q <;> simp
        have hrlen : r.length = t.length := by simpa using congrArg List.length hr
        have := List.length_filterMap_le Halt.middle r
        simp only [List.length_append, List.length_cons]; omega
      _ ≤ _ := htail.length_le_card
    obtain ⟨a, b, m, ha, hb', hm, link⟩ := choose_link pack ports hb budget hc.rel S hS c
    have nr {v : V} (hv : v ∈ a :: (m.toList ++ [b])) : lab v ≠ (c,true) := by
      rw [link.colored v hv]; simp
    let next : Halt I V := ⟨k,b,u,q⟩
    have cert : Certified C B blocked lab c y (next :: r) := tail b hb' (nr (by simp))
    refine ⟨a, m, next :: r, by simp [next, hr], fun x hx hnx ↦ ?_⟩
    apply cert.prepend ⟨hx, ha⟩ ⟨hnx, nr (by simp)⟩ _ link
    intro z hz
    refine ⟨(hm z hz).1, fun h ↦ (hm z hz).2 (List.mem_toFinset.mpr ?_)⟩
    exact mids_cons next r ▸ h

/-- Realize a prescribed simple full-pair chain between the two return
terminals. Every outgoing tag has a different source index. -/
theorem journey_on_chain (pack : Packed C E U B bad s) (ports : Ports B lab U.card)
    (hb : ∀ ij, (blocked ij).card ≤ 3 * U.card) (budget : Fintype.card I * s^778 < U.card)
    {cp : Colored V} {i j : I} {x y : V} (hx : x ∈ C i) (hy : y ∈ C j)
    (hnx : lab x ≠ (cp.1,true)) (hny : lab y ≠ (cp.1,true))
    (hstart : cp.2.getLast? = some x) (hend : cp.2.head? = some y) {t : List I}
    (hd : (i :: t).Nodup) (hc : (i :: t).IsChain (Full B U.card)) (hl : (i :: t).getLast? = some j) :
    ∃ r : List (Halt I V), Journey C lab cp r ∧
      (∀ z ∈ taggedLinks r, z.2 ∈ B z.1 ∧ z.2 ∉ blocked z.1) ∧ ((taggedLinks r).map Prod.fst).Nodup := by
  obtain ⟨u, m, r, hr, h⟩ := build pack ports hb budget hy hny t hd hc hl
  let stop : Halt I V := ⟨i,x,u,m⟩
  have hcert : Certified C B blocked lab cp.1 y (stop :: r) := h x hx hnx
  have hn : ((stop :: r).map Halt.idx).Nodup := by simpa only [List.map_cons, stop, hr] using hd
  refine ⟨stop :: r, ⟨List.cons_ne_nil _ _, hn, hstart.symm, hcert.finish.trans hend.symm,
    hcert.in_core, hcert.outside, hcert.middles, ?_, hcert.nonroute⟩,
    fun z hz ↦ ⟨(hcert.links z hz).mem, (hcert.links z hz).fresh⟩, tags_nodup hn⟩
  intro p hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hp)
  exact (hcert.links z hz).colored

end EG184.Routing.FindJourney
