import Submission.RouteBase
import Submission.RouteStep
import Submission.Allocate

/-! Iterate one-slot routing in a residual pool of edges, accounting for the
cost of each step with the supplied credit law. -/

namespace EG
open Finset
open scoped Classical

namespace RouteAll
variable {V : Finset ℕ} {E : Edges} {t : Targets V E}

/-- The residual pool contains every live rod edge and every still-listed
spoke at a target. The load reserve pays for options lost in later steps. -/
private structure Live (z : Placed t) (P : Finset Rod) (G : Edges) (A : ℕ → Finset ℕ) : Prop where
  sub : P ⊆ z.P
  listed : ∀ x, A x ⊆ t.opts x
  red : rodEdges P ⊆ G
  spoke : ∀ x ∈ t.T, ∀ b ∈ A x, s(x,b) ∈ G
  cap : ∀ x ∈ t.T, t.d x + 4 * loadAt P x ≤ 2 * (A x).card

private theorem tip_arc {p : Rod} {x : ℕ} (hx : x ∈ p.tips) : (x,p.b) ∈ p.arcs := by
  simp only [Rod.tips, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [Rod.arcs]

private theorem tip_info (z : Placed t) {p : Rod} (hp : p ∈ z.P) {x : ℕ} (hx : x ∈ p.tips) :
    x ∈ t.T ∧ p.b ∈ t.T ∧ s(x,p.b) ∈ E ∧ (p.b,x) ∉ t.A :=
  t.ori.1 x p.b ((z.valid p hp).1 (tip_arc hx))

private theorem edge_from_tip {p : Rod} {e : Sym2 ℕ} (he : e ∈ p.edges) :
    ∃ x ∈ p.tips, s(x,p.b) = e := by
  simp only [Rod.edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨p.a, by simp [Rod.tips], rfl⟩
  · exact ⟨p.c, by simp [Rod.tips], rfl⟩

/-- Unordered red edges still identify their rod: the orientation forbids
reversal, and the resulting ordered arc is fresh among all placed rods. -/
private theorem rod_unique (z : Placed t) {p q : Rod} (hp : p ∈ z.P) (hq : q ∈ z.P)
    {e : Sym2 ℕ} (hep : e ∈ p.edges) (heq : e ∈ q.edges) : p = q := by
  obtain ⟨x, hx, h₁⟩ := edge_from_tip hep
  obtain ⟨y, hy, h₂⟩ := edge_from_tip heq
  rcases Sym2.eq_iff.mp (h₁.trans h₂.symm) with h | h
  · exact z.fresh.elim_finset hp hq (x,p.b) (tip_arc hx) (by
      rw [h.1, h.2]; exact tip_arc hy)
  · exact False.elim ((tip_info z hp hx).2.2.2 (by
      rw [h.2, h.1]; exact (z.valid q hq).1 (tip_arc hy)))

private theorem spoke_not_red (z : Placed t) {P : Finset Rod} (hP : P ⊆ z.P)
    {x b : ℕ} (hb : b ∉ t.T) : s(x,b) ∉ rodEdges P := by
  intro h
  obtain ⟨p, hp, he⟩ := mem_biUnion.mp h
  obtain ⟨a, ha, eq⟩ := edge_from_tip he
  have ht := tip_info z (hP hp) ha
  rcases Sym2.eq_iff.mp eq with ⟨_, h⟩ | ⟨h, _⟩
  · exact hb (h ▸ ht.2.1)
  · exact hb (h ▸ ht.1)

private theorem load_split {P Q : Finset Rod} (hQ : Q ⊆ P) (x : ℕ) :
    loadAt (P \ Q) x + loadAt Q x = loadAt P x := by
  unfold loadAt
  have eq : (P \ Q).filter (fun p => x ∈ p.tips) =
      P.filter (fun p => x ∈ p.tips) \ Q.filter (fun p => x ∈ p.tips) := by
    ext p
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ hQ)

/-- Positive spending at a target removes at least one rod counted by its
load. The four units thereby released suffice for the at most two options. -/
private theorem remaining_capacity {P B : Finset Rod} {d : ℕ → ℕ} {A : ℕ → Finset ℕ} {j : ℕ}
    (s : Step B d A j) (hQ : s.Q ⊆ P) (x : ℕ)
    (cap : d x + 4 * loadAt P x ≤ 2 * (A x).card) :
    d x + 4 * loadAt (P \ s.Q) x ≤ 2 * (A x \ s.spend x).card := by
  have loads := load_split hQ x
  have opts := card_sdiff_add_card_eq_card (s.spend_sub x)
  rcases Nat.eq_zero_or_pos (s.spend x).card with hz | hpos
  · omega
  · obtain ⟨p, hp, hx⟩ := s.spend_at x (card_pos.mp hpos)
    have retired : 0 < loadAt s.Q x := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hx⟩⟩
    have few := s.spend_le x
    omega

/-- Everything used is in the pool. After deleting the used edges, the
remaining rods and the unspent options satisfy the same invariants. -/
private theorem remove_step {z : Placed t} {P B : Finset Rod} {G : Edges} {A : ℕ → Finset ℕ}
    {j : ℕ} (h : Live z P G A) (s : Step B t.d A j) (hQ : s.Q ⊆ P) :
    s.F ⊆ G ∧ Live z (P \ s.Q) (G \ s.F) (fun x => A x \ s.spend x) := by
  have hQz := hQ.trans h.sub
  have hRz : P \ s.Q ⊆ z.P := sdiff_subset.trans h.sub
  have use {e : Sym2 ℕ} (he : e ∈ s.F) : e ∈ rodEdges s.Q ∨
      ∃ x b, x ∈ t.T ∧ b ∉ t.T ∧ b ∈ s.spend x ∧ s(x,b) = e := by
    rcases s.uses e he with hr | ⟨x, b, hb, eq⟩
    · exact Or.inl hr
    · obtain ⟨p, hp, htip⟩ := s.spend_at x ⟨b, hb⟩
      have hx := (tip_info z (hQz hp) htip).1
      have blue := disjoint_left.mp (t.blue x hx) (h.listed x (s.spend_sub x hb))
      exact Or.inr ⟨x, b, hx, blue, hb, eq⟩
  refine ⟨?_, ⟨hRz, fun x => sdiff_subset.trans (h.listed x), ?_, ?_,
    fun x hx => remaining_capacity s hQ x (h.cap x hx)⟩⟩
  · intro e he
    rcases use he with hr | ⟨x, b, hx, _, hb, rfl⟩
    · exact h.red (Route.rodEdges_mono hQ hr)
    · exact h.spoke x hx b (s.spend_sub x hb)
  · intro e he
    refine mem_sdiff.mpr ⟨h.red (Route.rodEdges_mono sdiff_subset he), ?_⟩
    intro hf
    rcases use hf with hr | ⟨x, b, _, hb, _, rfl⟩
    · obtain ⟨p, hp, hep⟩ := mem_biUnion.mp he
      obtain ⟨q, hq, heq⟩ := mem_biUnion.mp hr
      have eq := rod_unique z (hRz hp) (hQz hq) hep heq
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    · exact spoke_not_red z hRz hb he
  · intro x hx b hb
    obtain ⟨ha, free⟩ := mem_sdiff.mp hb
    have blue := disjoint_left.mp (t.blue x hx) (h.listed x ha)
    refine mem_sdiff.mpr ⟨h.spoke x hx b ha, ?_⟩
    intro hf
    rcases use hf with hr | ⟨y, c, hy, _, hc, eq⟩
    · exact spoke_not_red z hQz blue hr
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨hyb, _⟩
      · exact free hc
      · exact blue (hyb ▸ hy)

private theorem rod_geometry (ho : On E V) (z : Placed t) {p : Rod} (hp : p ∈ z.P) :
    (p.a ≠ p.b ∧ p.b ≠ p.c ∧ p.a ≠ p.c) ∧ p.verts ⊆ t.T := by
  have ha := tip_info z hp (x := p.a) (by simp [Rod.tips])
  have hc := tip_info z hp (x := p.c) (by simp [Rod.tips])
  exact ⟨⟨(ho _ _ ha.2.2.1).2.2, (ho _ _ hc.2.2.1).2.2.symm, (z.valid p hp).2⟩,
    insert_subset ha.1 (insert_subset ha.2.1 (singleton_subset_iff.mpr hc.1))⟩

private theorem make_step (ho : On E V) {z : Placed t} {P : Finset Rod} {G : Edges}
    {A : ℕ → Finset ℕ} (h : Live z P G A) {j : ℕ} (hn : (batch P z.slot j).Nonempty) :
    Nonempty (Step (batch P z.slot j) t.d A j) := by
  have parts {p : Rod} (hp : p ∈ batch P z.slot j) : p ∈ z.P ∧ z.slot p = j :=
    ⟨h.sub (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  refine routeStep hn (fun _ hp => (rod_geometry ho z (parts hp).1).1) ?_ ?_ ?_ ?_
  · intro p hp q hq hpq
    exact z.sep p (parts hp).1 q (parts hq).1 hpq ((parts hp).2.trans (parts hq).2.symm)
  · intro p hp x hx q hq
    have hxT := (tip_info z (parts hp).1 hx).1
    exact (t.blue x hxT).mono (h.listed x) (rod_geometry ho z (parts hq).1).2
  · intro p hp x hx
    have cap := h.cap x (tip_info z (parts hp).1 hx).1
    omega
  · intro p hp
    exact (parts hp).2 ▸ z.bounded p (parts hp).1

private theorem initial (z : Placed t) : Live z z.P E t.opts := by
  refine ⟨Subset.rfl, fun _ => Subset.rfl, ?_, fun x hx b hb => (t.supply x hx b hb).2.1, ?_⟩
  · intro e he
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
    obtain ⟨x, hx, rfl⟩ := edge_from_tip he
    exact (tip_info z hp hx).2.2.1
  · intro x hx
    have avail := t.avail x hx
    have load := t.load x hx
    have rods := z.loadAt_le_outN x
    omega

private theorem run_live (ho : On E V) (z : Placed t) (law : CreditLaw) (n : ℕ) :
    ∀ (P : Finset Rod) (G : Edges) (A : ℕ → Finset ℕ), P.card = n → Live z P G A →
      ∃ F ⊆ G, ∃ k : ℕ, rodEdges P ⊆ F ∧ Pay F k ∧ (k : ℝ) ≤ credit P z.slot t.d A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P G A hn h
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, empty_subset _, 0, by simp [rodEdges], Pay.empty, by simp [credit, tickets]⟩
    · let j := z.slot p
      have hnB : (batch P z.slot j).Nonempty := ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      obtain ⟨s⟩ := make_step ho h hnB
      have hQ : s.Q ⊆ P := s.sub.trans (filter_subset ..)
      obtain ⟨hs, live'⟩ := remove_step h s hQ
      have hlt : (P \ s.Q).card < n := hn ▸ card_lt_card (sdiff_ssubset hQ s.nonempty)
      obtain ⟨F, hF, k, cov, paid, budget⟩ := ih _ hlt (P \ s.Q) (G \ s.F) _ rfl live'
      have step_budget := law P z.slot t.d A j s (fun q hq => z.bounded q (h.sub hq))
        (fun q hq x hx b hb => (t.supply x (tip_info z (h.sub hq) hx).1 b (h.listed x hb)).2.2)
      refine ⟨s.F ∪ F, union_subset hs (hF.trans sdiff_subset), s.k + k, ?_,
        Pay.add (disjoint_sdiff.mono_right hF) s.paid paid, ?_⟩
      · intro e he
        obtain ⟨q, hq, heq⟩ := mem_biUnion.mp he
        by_cases hit : q ∈ s.Q
        · exact mem_union_left _ (s.covers (mem_biUnion.mpr ⟨q, hit, heq⟩))
        · exact mem_union_right _ (cov (mem_biUnion.mpr ⟨q, mem_sdiff.mpr ⟨hq, hit⟩, heq⟩))
      · rw [Nat.cast_add]
        exact (add_le_add (le_refl (s.k : ℝ)) budget).trans step_budget

end RouteAll

/-- Pay for a subcollection of the original edges covering every placed rod,
within the credit of the original placement and option lists. -/
theorem runRouting {V : Finset ℕ} {E : Edges} (ho : On E V) (t : Targets V E) (z : Placed t)
    (law : CreditLaw) : ∃ F ⊆ E, ∃ k : ℕ, rodEdges z.P ⊆ F ∧ Pay F k ∧
      (k : ℝ) ≤ credit z.P z.slot t.d t.opts :=
  RouteAll.run_live ho z law z.P.card z.P E t.opts rfl (RouteAll.initial z)

end EG
