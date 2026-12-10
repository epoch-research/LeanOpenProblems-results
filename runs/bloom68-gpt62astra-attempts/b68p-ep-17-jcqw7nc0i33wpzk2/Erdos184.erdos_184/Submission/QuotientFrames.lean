import Submission.QuotientFramesCycle

/-!
# Lifting a general child partition (§3)

Lift the list witnessing `Cost`, retaining its multiplicities. Single edges are paid and
each cycle becomes one visit frame. Sum the incidence charges *before* using the quotient
load hypothesis: that hypothesis is a budget for the entire child, not for each piece.
-/

namespace EG184
namespace QuotientData

variable {g : Region} (Q : QuotientData g)

/-- Invariant for a sublist of the certificate. Its budget is its own edge multiset. -/
private def Lifted (E : Multiset Edge) (n : ℕ) : Prop :=
  ∃ P : Framing (E.map Q.lift), P.price = n ∧ (∀ f ∈ P.fs, LocalFrame g f) ∧
    ∀ w, P.load w ≤ Q.incidence w E

private theorem lifted_paid {E : Multiset Edge} {n : ℕ} (h : Cost (E.map Q.lift) n) :
    Q.Lifted E n :=
  ⟨Framing.ofCost h, Framing.price_ofCost h, (Framing.ok_ofCost h g).local_ok,
    fun _ => Nat.zero_le _⟩

private theorem lifted_piece {E : Multiset Edge} (p : Piece E) (hE : ∀ e ∈ E, e ∈ Q.E) :
    Q.Lifted E 1 := by
  rcases p with ⟨e, _, rfl⟩ | ⟨c, hn, h₃, rfl⟩
  · apply Q.lifted_paid
    apply cost_piece
    exact Or.inl ⟨Q.lift e, Q.lift_nondiag _ (hE _ (Multiset.mem_singleton_self _)),
      Multiset.map_singleton ..⟩
  · let C : Q.ChildCycle := ⟨c, hn, h₃, hE⟩
    let P : Framing ((↑(cycleEdges c) : Multiset Edge).map Q.lift) :=
      { fs := [C.frame], paid := 0, units := 0, pay := cost_nil
        account := by simpa using C.fixedEdges }
    refine ⟨P, rfl, ?_, ?_⟩
    · intro f hf
      obtain rfl : f = C.frame := List.mem_singleton.mp hf
      exact C.localFrame
    · intro w
      change C.frame.load w + 0 ≤ _
      exact (Nat.add_zero _).symm ▸ C.load_le_incidence w

private theorem lifted_list (L : List (Multiset Edge)) (cert : ∀ E ∈ L, Piece E)
    (real : ∀ e ∈ L.sum, e ∈ Q.E) : Q.Lifted L.sum L.length := by
  induction L with
  | nil => exact Q.lifted_paid cost_nil
  | cons E L ih =>
    have mem (e : Edge) : e ∈ (E :: L).sum ↔ e ∈ E ∨ e ∈ L.sum := by
      rw [List.sum_cons, Multiset.mem_add]
    obtain ⟨P, hp, lp, ep⟩ := Q.lifted_piece (cert E List.mem_cons_self)
      (fun e he => real e ((mem e).mpr (.inl he)))
    obtain ⟨S, hs, ls, es⟩ := ih (fun A hA => cert A (List.mem_cons_of_mem E hA))
      (fun e he => real e ((mem e).mpr (.inr he)))
    unfold Lifted
    rw [List.sum_cons, Multiset.map_add]
    refine ⟨P.add S, ?_, ?_, ?_⟩
    · rw [Framing.price_add, hp, hs, List.length_cons, Nat.add_comm]
    · intro f hf; exact (List.mem_append.mp hf).elim (lp f) (ls f)
    · intro w; rw [Framing.load_add, map_add]; exact Nat.add_le_add (ep w) (es w)

/-- The quotient only bounds incidences on class vertices. Off the classes the local
same-class property gives zero load, regardless of the number of incident real edges. -/
private theorem no_ends_off_classes {E : Multiset Edge} (P : Framing E)
    (h : ∀ f ∈ P.fs, LocalFrame g f) (w : ℕ) (hw : ¬ ∃ U ∈ g.us, w ∈ U) : P.load w = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨U, hU, ha, hb⟩ := (h f hf).same_class i
  have hnot : w ∉ U := fun hmem => hw ⟨U, hU, hmem⟩
  have hs : f.src i ≠ w := fun he => hnot (he ▸ ha)
  have hd : f.dst i ≠ w := fun he => hnot (he ▸ hb)
  simp [hs, hd]

private theorem incidence_eq (w : ℕ) : Q.incidence w Q.E.val = (Q.E.filter fun e => w ∈ Q.lift e).card :=
  Multiset.countP_eq_card_filter ..

end QuotientData

/-- Lift any child partition with no increase in price and total end load at most `g.D`. -/
theorem quotient_frames (g : Region) (Q : QuotientData g) {k} (h : Cost Q.E.val k) :
    ∃ P : Framing (Q.E.val.map Q.lift), P.price ≤ k ∧ P.OK g g.D := by
  obtain ⟨L, cert, hsum, hk⟩ := h
  have hl := Q.lifted_list L cert (by rw [hsum]; exact fun _ he => he)
  unfold QuotientData.Lifted at hl
  rw [hsum] at hl
  obtain ⟨P, hp, locals, ends⟩ := hl
  refine ⟨P, hp.trans_le hk, locals, ?_⟩
  intro w _
  by_cases hc : ∃ U ∈ g.us, w ∈ U
  · obtain ⟨U, hU, hw⟩ := hc
    exact (ends w).trans ((Q.incidence_eq w).symm ▸ Q.load U hU w hw)
  · rw [QuotientData.no_ends_off_classes P locals w hc]; exact Nat.zero_le _

end EG184
