import Submission.TipFinite

namespace Erdos548.Tip
open SimpleGraph Finset

/-- All orderings of a finite set, with no multiplicities. -/
private def orderings {α : Type*} (s : Finset α) : Finset (List α) :=
  ⟨s.val.lists, Multiset.lists_nodup_finset s⟩

private theorem card_orderings {α : Type*} (s : Finset α) :
    (orderings s).card = s.card.factorial := by
  change s.val.lists.card = _
  rw [← s.coe_toList, Multiset.lists_coe, Multiset.coe_card, List.length_permutations,
    Finset.length_toList]

private abbrev BaseInput {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :=
  (d : G.Dart) × ↥(orderings (univ.erase d.fst))

variable {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) [DecidableRel T.Adj]
  (G : SimpleGraph W)

private theorem no_slots (hV : Fintype.card V = 2) (w : V) : T.degree w - 1 = 0 := by
  have := T.degree_lt_card_verts w
  omega

/-- Send the two roles to the endpoints of the dart. Its second endpoint is the
separator in the input ordering; all other entries go in `free` or `tail`. -/
private theorem realize_base [DecidableEq V] [DecidableEq W] (u v : V) (huv : u ≠ v)
    (hpins : univ = ({u, v} : Finset V)) (hV : Fintype.card V = 2)
    (d : G.Dart) (l : List W) (hl : (l : Multiset W) = (univ.erase d.fst).val) :
    ∃ r : Rec T G, r.f u = d.fst ∧ r.f v = d.snd ∧ r.free ++ d.snd :: r.tail = l := by
  have casesV (i : V) : i = u ∨ i = v := by
    simpa [hpins] using (mem_univ i)
  have hvu := huv.symm
  let f : T.Copy G := {
    toHom := ⟨fun i => if i = u then d.fst else d.snd, by
      intro i j hij
      have hn := hij.ne
      rcases casesV i with rfl | rfl <;> rcases casesV j with rfl | rfl <;>
        simp_all [d.adj.symm]⟩
    injective' := by
      intro i j he
      change (if i = u then d.fst else d.snd) = (if j = u then d.fst else d.snd) at he
      rcases casesV i with rfl | rfl <;> rcases casesV j with rfl | rfl <;>
        simp_all }
  have hfu : f u = d.fst := if_pos rfl
  have hfv : f v = d.snd := if_neg huv.symm
  have hy : d.snd ∈ l := by
    change d.snd ∈ (l : Multiset W)
    rw [hl, Finset.mem_val]
    simp
  obtain ⟨s, t, hst⟩ := List.append_of_mem hy
  have hmass : ({d.fst} : Multiset W) + (l : Multiset W) = univ.val := by
    rw [hl, Finset.erase_val, Multiset.singleton_add, Multiset.cons_erase (mem_univ d.fst)]
  refine ⟨{ f := f, blocks := fun _ => [], free := s, tail := t,
            lens := fun w => (no_slots T hV w).symm, neg := by simp, mass := ?_ },
          hfu, hfv, hst.symm⟩
  simp only [List.flatten_nil, Multiset.coe_nil, add_zero, hpins, Finset.sum_pair huv, hfu, hfv]
  rw [hst] at hmass
  change {d.fst} + ((s : Multiset W) + ({d.snd} + (t : Multiset W))) = _ at hmass
  convert hmass using 1
  ac_rfl

private theorem base_embedding [DecidableEq W] (hV : Fintype.card V = 2) :
    Nonempty (BaseInput G ↪ Rec T G) := by
  classical
  obtain ⟨u, v, huv, hpins⟩ := Finset.card_eq_two.mp (card_univ.trans hV)
  let read (r : Rec T G) := ((r.f u, r.f v), r.free ++ r.f v :: r.tail)
  let key (p : BaseInput G) := (p.1.toProd, p.2.val)
  have build (p : BaseInput G) : ∃ r : Rec T G, read r = key p := by
    obtain ⟨d, l, hl⟩ := p
    have hl' := ((Multiset.mem_lists_iff (univ.erase d.fst).val l).mp hl).symm
    obtain ⟨r, hru, hrv, hr⟩ := realize_base T G u v huv hpins hV d l hl'
    exact ⟨r, by simp [read, key, hru, hrv, hr]⟩
  choose enc henc using build
  refine ⟨⟨enc, ?_⟩⟩
  rintro ⟨d, l⟩ ⟨e, m⟩ he
  have H := (henc ⟨d, l⟩).symm.trans ((congrArg read he).trans (henc ⟨e, m⟩))
  have hd : d = e := Dart.ext _ _ (congrArg Prod.fst H)
  subst e
  exact congrArg (Sigma.mk d) (Subtype.ext (congrArg Prod.snd H))

/-- Each directed edge and each ordering of the labels other than its first
endpoint gives a distinct base record. -/
theorem base_bound (hV : Fintype.card V = 2) :
    2 * G.edgeSet.ncard * (Fintype.card W - 1).factorial ≤ Nat.card (Rec T G) := by
  classical
  obtain ⟨e⟩ := base_embedding T G hV
  calc
    2 * G.edgeSet.ncard * (Fintype.card W - 1).factorial =
        Fintype.card G.Dart * (Fintype.card W - 1).factorial := by
      rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    _ = Nat.card (BaseInput G) := by
      rw [Nat.card_eq_fintype_card]
      change _ = Fintype.card (Σ d : G.Dart, ↥(orderings (univ.erase d.fst)))
      rw [Fintype.card_sigma]
      simp [card_orderings, Finset.card_erase_of_mem]
    _ ≤ _ := Nat.card_le_card_of_injective e e.injective

end Erdos548.Tip
