import Submission.PacketFlow

/-!
# Constant-size replay of a packet matching

A group of consecutive translates of one row is stored by its span and first
row. Intervals of vertices are disjoint, and checking just the last row suffices
to check **every** dominance incidence in the group. Thus replay of a cut with
three templates takes a bounded number of comparisons, independent of `k`.
-/
namespace Erdos1020.RankFourFlow
open RankFourBox

/-- Disjoint, ascending coordinate intervals, all with valid endpoints. -/
def safe (n : ℕ) (p : Packet) : Prop :=
  let q := unpack p.2; 0 < p.1 ∧ 0 < q.1 ∧ q.1+p.1 ≤ q.2.1 ∧ q.2.1+p.1 ≤ q.2.2.1 ∧
    q.2.2.1+p.1 ≤ q.2.2.2 ∧ q.2.2.2+p.1 ≤ n+1
instance (n) (p) : Decidable (safe n p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def apart (p r : Packet) := (verts (unpack p.2)).all fun x ↦ (verts (unpack r.2)).all fun y ↦
  decide (x+p.1 ≤ y ∨ y+r.1 ≤ x)

def cap (p : Packet) := shift (unpack p.2) (p.1-1)

private lemma within {n : ℕ} {p : Packet} (hp : safe n p) {x : Tuple} (hx : x ∈ p.rows) :
    valid n x ∧ x ≤ cap p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; have hh := List.mem_range.mp hj
  simp only [safe] at hp; simp only [valid,asc,cap,shift,Prod.le_def]; omega

private lemma group_nodup {n : ℕ} (p : Packet) (hp : safe n p) : (p.rows.flatMap verts).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq; have := (within hp hq).1
    rcases q with ⟨a,b,c,d⟩; simp only [valid,asc] at this; simp [verts]; omega
  · rw [Packet.rows,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro j l hj hl hlt x hx hx'
    have hj' := List.mem_range.mp hj; have hl' := List.mem_range.mp hl
    simp only [verts,shift,List.mem_cons,List.not_mem_nil,or_false] at hx hx'; simp only [safe] at hp; omega

private lemma packets_nodup {n : ℕ} {ps : List Packet} (h₁ : ∀ p ∈ ps, safe n p)
    (h₂ : ps.Pairwise fun p r ↦ apart p r = true) : ((ps.flatMap Packet.rows).flatMap verts).Nodup := by
  rw [List.flatMap_assoc,List.nodup_flatMap]
  refine ⟨fun p hp ↦ group_nodup p (h₁ p hp), h₂.imp ?_⟩
  intro p r hp x hx hy
  obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hx; obtain ⟨t,ht,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  have shift_mem {q : Tuple} {s x : ℕ} (hx : x ∈ verts (shift q s)) : ∃ a ∈ verts q, x=a+s := by
    simp only [verts,shift,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; rcases hx with h|h|h|h <;> grind
  obtain ⟨a,ha,hea⟩ := shift_mem hx; obtain ⟨b,hb,heb⟩ := shift_mem hy
  have := List.mem_range.mp hi; have := List.mem_range.mp hj
  simp only [apart,List.all_eq_true,decide_eq_true_eq] at hp; have := hp a ha b hb; omega

/-- All test-row domination checks are on packet caps, not on `k` explicit rows. -/
def Cut.prefixOK (k tab : ℕ) (c : Cut) : Bool :=
  (c.packs.map Prod.fst).sum == k && decide (c.packs.Pairwise (fun p r ↦ apart p r = true)) &&
    c.packs.all (fun p ↦ decide (safe (4*k) p) &&
      (decide (cap p ≤ star k) || decide (cap p ≤ tail k) ||
      c.ids.any (fun i ↦ decide (valid (4*k) (lookup tab i) ∧ cap p ≤ lookup tab i))))

theorem Cut.ok_of_prefix {k tab : ℕ} {c : Cut} (hc : c.prefixOK k tab) : c.ok k tab := by
  simp only [Cut.prefixOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at hc
  obtain ⟨⟨hlen,hdis⟩,hparts⟩ := hc
  simp only [Cut.ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.any_eq_true]
  refine ⟨⟨?_,packets_nodup (fun p hp ↦ (hparts p hp).1) hdis⟩,?_⟩
  · simpa [List.length_flatMap,Packet.rows] using hlen
  · intro q hq; obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hsa,hc⟩ := hparts p hp; obtain ⟨hv,hup⟩ := within hsa hq; refine ⟨hv,?_⟩
    rcases hc with (hs|ht)|⟨i,hi,hv,hs⟩
    · exact Or.inl (Or.inl (hup.trans hs))
    · exact Or.inl (Or.inr (hup.trans ht))
    · exact Or.inr ⟨i,hi,hv,hup.trans hs⟩

def Cuts.prefixOK (k tab : ℕ) : Cuts → Bool
  | .leaf c => c.prefixOK k tab
  | .join a b => a.prefixOK k tab && b.prefixOK k tab

theorem Cuts.ok_of_prefix {k tab : ℕ} (cs : Cuts) (hc : cs.prefixOK k tab) : cs.ok k tab := by
  induction cs with
  | leaf c => exact Cut.ok_of_prefix hc
  | join a b ha hb => obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hc; exact Bool.and_eq_true_iff.mpr ⟨ha hx,hb hy⟩

end Erdos1020.RankFourFlow
