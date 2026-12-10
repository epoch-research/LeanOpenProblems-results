import Submission.FramedRoutingMargins
import Submission.Routing

/-! # One request per actual gap occurrence

Labels are positions in the framing list, not frames modulo equality. Likewise the
request indices retain the position of each gap, even when two port pairs coincide.
-/

namespace EG184.FramedRouting
noncomputable section
open Routing

variable {E : Multiset Edge}

abbrev Label (P : Framing E) := Fin P.fs.length
abbrev frame (P : Framing E) (i : Label P) := P.fs.get i
abbrev Occ (P : Framing E) := (i : Label P) × (frame P i).Gap

/-- Bijection to the index type of `Routing.Solution`. -/
def number (P : Framing E) := Fintype.equivFin (Occ P)

/-- Use the class containing the source. `same_class` certifies that this class
exists and contains both ports of the gap. -/
def gapRequest (g : Region) (P : Framing E) (t : Occ P) : Request :=
  let f := frame P t.1
  ⟨t.1.val, f.src t.2, f.dst t.2, g.part (f.src t.2)⟩

def request (g : Region) (P : Framing E) (j : Fin (Fintype.card (Occ P))) : Request :=
  gapRequest g P ((number P).symm j)

@[simp] theorem request_number (g : Region) (P : Framing E) (t : Occ P) :
    request g P (number P t) = gapRequest g P t := by simp [request]

/-- All prescribed vertices are forbidden for this label, even prescribed vertices
at fixed positions. Numbers not used as labels can have an empty forbidden set. -/
def forbidden (P : Framing E) (l : ℕ) : Finset ℕ :=
  if h : l < P.fs.length then (frame P ⟨l,h⟩).verts.toFinset else ∅

@[simp] theorem forbidden_label (P : Framing E) (i : Label P) :
    forbidden P i.val = (frame P i).verts.toFinset := by simp [forbidden, i.isLt]

theorem ports {g : Region} {P : Framing E} {L : ℕ} (hok : P.OK g L) (t : Occ P) :
    let r := gapRequest g P t
    r.U ∈ g.us ∧ r.x ∈ r.U ∧ r.y ∈ r.U ∧ r.x ≠ r.y := by
  obtain ⟨U, hu, hx, hy⟩ := (hok.local_ok _ (P.fs.get_mem t.1)).same_class t.2
  dsimp only [gapRequest]; rw [g.part_eq hu hx]
  exact ⟨hu, hx, hy, (frame P t.1).src_ne_dst t.2⟩

/-- Reindexing the end charges gives precisely the original list ledger. -/
theorem endLoad_eq (g : Region) (P : Framing E) (v : ℕ) :
    endLoad Finset.univ (request g P) v = P.load v := calc
  _ = ∑ t : Occ P, (gapRequest g P t).endsAt v :=
    (number P).symm.sum_comp fun t => (gapRequest g P t).endsAt v
  _ = ∑ i : Label P, (frame P i).load v := Fintype.sum_sigma _
  _ = P.load v := Fin.sum_univ_fun_getElem P.fs (Frame.load · v)

/-- A label fiber is the gap set of one list occurrence, not the union of gap
sets of all equal frames. The unseen labels have no requests. -/
theorem label_bound {g : Region} {P : Framing E} {L : ℕ} (hok : P.OK g L) (l : ℕ) :
    (Finset.univ.filter fun j => (request g P j).label = l).card ≤ g.K := by
  classical
  calc
    _ = ∑ t : Occ P, if t.1.val = l then 1 else 0 := by
      rw [Finset.card_filter]
      exact (number P).symm.sum_comp fun t => if t.1.val = l then 1 else 0
    _ = ∑ i : Label P, if i.val = l then (frame P i).gaps.card else 0 := by
      rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val = l <;> simp [hi]
    _ ≤ g.K := by
      by_cases hl : l < P.fs.length
      · let i : Label P := ⟨l,hl⟩
        have test (j : Label P) : j.val = l ↔ j = i := @Fin.val_inj _ j i
        simpa only [test, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
          (hok.local_ok _ (P.fs.get_mem i)).gap_count
      · have ne (i : Label P) : i.val ≠ l := by have := i.isLt; omega
        simp [ne]

/-- Simultaneous, edge-disjoint four-edge connectors for every registered gap.
No cardinality or supply hypotheses in addition to `Region` and `Framing.OK`
are needed; in particular the ports need not themselves have common neighbors. -/
theorem solution (g : Region) {P : Framing E} {L : ℕ} (hok : P.OK g L)
    (hL : L ≤ 4*g.D+6) {links : Finset Edge} (hlinks : ∀ v ∈ g.W, (N links g.W v).card ≤ g.D) :
    ∃ a, Solution g.F links g.W g.R (g.m/g.p^3) (g.m/g.p^6+1) (request g P) (forbidden P) a := by
  let r := request g P
  have info (j : Fin (Fintype.card (Occ P))) : (r j).U ∈ g.us ∧ (r j).x ∈ (r j).U ∧
      (r j).y ∈ (r j).U ∧ (r j).x ≠ (r j).y := ports hok ((number P).symm j)
  have hU (j) : (r j).U ⊆ g.W := (g.cls.class_sub (info j).1).trans Finset.sdiff_subset
  have hends (v) (hv : v ∈ g.W) : endLoad Finset.univ r v ≤ L :=
    (endLoad_eq g P v).le.trans (hok.ends v hv)
  have hn := (two_mul_le_end_budget (fun j => ⟨hU j (info j).2.1, hU j (info j).2.2.1⟩) hends).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card g.core.W_sub))
  obtain ⟨hzroom, hwroom⟩ := margins g hn hL
  apply joint_routing (r := r) g.res.sub hU (fun j => (info j).2) hlinks hends (label_bound hok)
    _ _ _ _ (Nat.succ_pos _) hzroom hwroom
  · intro j
    let i := ((number P).symm j).1
    change (g.R ∩ (r j).U ∩ forbidden P i.val).card ≤ 8*g.K
    rw [forbidden_label]; exact (hok.local_ok _ (P.fs.get_mem i)).inner_forbidden _ (info j).1
  · intro l
    by_cases hl : l < P.fs.length
    · simpa only [forbidden, dif_pos hl] using (hok.local_ok _ (P.fs.get_mem ⟨l,hl⟩)).forbidden
    · simp [forbidden, hl]
  · exact fun j => g.res.relay_supply (info j).1 (info j).2.1 (info j).2.2.1 (info j).2.2.2
  · exact fun _ hx _ hz hf => g.res.common_supply hx hz hf

end
end EG184.FramedRouting
