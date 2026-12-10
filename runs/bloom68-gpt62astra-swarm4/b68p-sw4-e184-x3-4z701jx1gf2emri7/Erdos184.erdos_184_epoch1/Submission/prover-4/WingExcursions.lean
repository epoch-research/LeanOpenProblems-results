import Submission.PortAPI

/-! Pairing incident edges at outsiders and bounding the resulting conflicts. -/
namespace E184.Wing

structure Exc where
  x : ℕ
  mid : ℕ
  z : ℕ
  deriving DecidableEq

def Exc.edges (p : Exc) : Edges := {s(p.x,p.mid), s(p.z,p.mid)}
def Exc.ends (p : Exc) : Nodes := {p.x,p.z}
def Exc.verts (p : Exc) : Nodes := insert p.mid p.ends
def Exc.word (p : Exc) : List ℕ := [p.x,p.mid,p.z]
def Exc.tips (p : Exc) : List ℕ := [p.x,p.z]

@[simp] theorem Exc.mem_ends {p : Exc} {a : ℕ} : a ∈ p.ends ↔ a = p.x ∨ a = p.z := by
  simp [Exc.ends]

theorem Exc.end_edge {p : Exc} {a : ℕ} (h : a ∈ p.ends) : s(a,p.mid) ∈ p.edges := by
  rcases Exc.mem_ends.mp h with rfl | rfl <;> simp [Exc.edges]

structure Legal (l d : Nodes) (E : Edges) (p : Exc) : Prop where
  left : p.x ∈ l
  right : p.z ∈ l
  outside : p.mid ∈ d
  ne : p.x ≠ p.z
  sub : p.edges ⊆ E

theorem Legal.end_mem {l d E p a} (h : Legal l d E p) (ha : a ∈ p.ends) : a ∈ l := by
  rcases Exc.mem_ends.mp ha with rfl | rfl
  · exact h.left
  · exact h.right

structure Pairing (l d : Nodes) (E : Edges) where
  S : Finset Exc
  odd : Edges
  odd_sub : odd ⊆ E
  singles : ∀ y ∈ d, (nbrs l odd y).card ≤ 1
  legal : ∀ p ∈ S, Legal l d E p
  separated : (S : Set Exc).PairwiseDisjoint Exc.edges
  cover : S.biUnion Exc.edges = E \ odd

/-- Remove two actual edges at a common outsider until every outsider has at most
one remaining neighbor. Removed edges never return to the work set. -/
theorem pairing (l d : Nodes) (E : Edges) : Nonempty (Pairing l d E) := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases done : ∀ y ∈ d, (nbrs l E y).card ≤ 1
    · exact ⟨⟨∅, E, fun _ h => h, done, by simp, by simp, by simp⟩⟩
    push Not at done
    obtain ⟨y, hy, hcount⟩ := done
    obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcount
    obtain ⟨hxl, hxe⟩ := Finset.mem_filter.mp hx
    obtain ⟨hzl, hze⟩ := Finset.mem_filter.mp hz
    let p : Exc := ⟨x,y,z⟩
    have sub : p.edges ⊆ E := by
      intro e he
      simp only [Exc.edges, p, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa only [Sym2.eq_swap (a := x) (b := y)] using hxe
      · simpa only [Sym2.eq_swap (a := z) (b := y)] using hze
    have ne : p.edges.Nonempty := ⟨s(x,y), by simp [p, Exc.edges]⟩
    obtain ⟨P⟩ := ih (E \ p.edges) (Finset.sdiff_ssubset sub ne)
    have sep {q} (hq : q ∈ P.S) : Disjoint p.edges q.edges :=
      Finset.disjoint_sdiff.mono_right (P.legal q hq).sub
    refine ⟨⟨insert p P.S, P.odd, P.odd_sub.trans Finset.sdiff_subset, P.singles, ?_, ?_, ?_⟩⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hxl, hzl, hy, hxz, sub⟩
      · exact { P.legal q hq with sub := (P.legal q hq).sub.trans Finset.sdiff_subset }
    · intro q hq r hr hqr
      rcases Finset.mem_insert.mp hq with rfl | hq <;> rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hqr rfl).elim
      · exact sep hr
      · exact (sep hq).symm
      · exact P.separated hq hr hqr
    · rw [Finset.biUnion_insert, P.cover]
      ext e
      have hsub := @sub e
      have ho := @P.odd_sub e
      simp only [Finset.mem_sdiff, Finset.mem_union] at *
      tauto

variable {l d : Nodes} {E : Edges} (P : Pairing l d E)

/-- A used edge has a unique owning excursion. -/
theorem Pairing.owner {p q : Exc} (hp : p ∈ P.S) (hq : q ∈ P.S) {e : Edge}
    (he : e ∈ p.edges) (hf : e ∈ q.edges) : p = q :=
  by_contra fun h => Finset.disjoint_left.mp (P.separated hp hq h) he hf

def Pairing.atEnd (a : ℕ) := P.S.filter fun p => a ∈ p.ends
def Pairing.atMid (a : ℕ) := P.S.filter fun p => p.mid = a

/-- At a fixed tip, the outsider is an injective charge to a graph neighbor. -/
theorem Pairing.end_bound {V : Nodes} (hd : d ⊆ V) {τ : ℕ}
    (deg : ∀ a ∈ l, (nbrs V E a).card ≤ τ) (a : ℕ) : (P.atEnd a).card ≤ τ := by
  by_cases ha : a ∈ l
  · apply le_trans _ (deg a ha)
    apply Finset.card_le_card_of_injOn Exc.mid
    · intro p hp
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hd (P.legal p hs).outside, (P.legal p hs).sub (p.end_edge he)⟩
    · intro p hp q hq eq
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hq
      exact P.owner hs ht (p.end_edge he) (eq ▸ q.end_edge hf)
  · have hz : P.atEnd a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      exact ha ((P.legal p hs).end_mem he)
    simp [hz]

/-- Two distinct light slots are consumed per excursion through this outsider. -/
theorem Pairing.mid_bound {c : Nodes} (hl : l ⊆ c) (a : ℕ) :
    (P.atMid a).card ≤ c.card / 2 := by
  classical
  let T := P.atMid a
  have hd : (T : Set Exc).PairwiseDisjoint Exc.ends := by
    intro p hp q hq hn
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨ht, hm'⟩ := Finset.mem_filter.mp hq
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hn (P.owner hs ht (p.end_edge hx) ((hm.trans hm'.symm) ▸ q.end_edge hx'))
  have sub : T.biUnion Exc.ends ⊆ c := by
    intro x hx
    obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hx
    exact hl ((P.legal p (Finset.mem_filter.mp hp).1).end_mem he)
  have hcard : (T.biUnion Exc.ends).card = T.card * 2 := by
    calc
      _ = ∑ p ∈ T, p.ends.card := Finset.card_biUnion hd
      _ = ∑ _p ∈ T, (2 : ℕ) := Finset.sum_congr rfl (fun p hp =>
        Finset.card_pair (P.legal p (Finset.mem_filter.mp hp).1).ne)
      _ = T.card * 2 := by simp
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (hcard ▸ Finset.card_le_card sub)

/-- Bound the entire conflicting set (even counting the given excursion itself). -/
theorem Pairing.conflicts {V c : Nodes} (hl : l ⊆ c) (hd : d ⊆ V) (hcd : Disjoint c d)
    {τ : ℕ} (deg : ∀ a ∈ l, (nbrs V E a).card ≤ τ) {p : Exc} (hp : p ∈ P.S) :
    (P.S.filter (fun q => ¬ Disjoint p.verts q.verts)).card ≤ 2 * τ + c.card / 2 := by
  have sub : P.S.filter (fun q => ¬ Disjoint p.verts q.verts) ⊆
      (P.atEnd p.x ∪ P.atEnd p.z) ∪ P.atMid p.mid := by
    intro q hq
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hn
    have hh := P.legal p hp
    have hj := P.legal q hs
    rcases Finset.mem_insert.mp hv with hm | he
    · rcases Finset.mem_insert.mp hv' with hm' | he'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hm'.symm.trans hm⟩)
      · exact (Finset.disjoint_left.mp hcd (hl (hj.end_mem he')) (hm ▸ hh.outside)).elim
    · rcases Finset.mem_insert.mp hv' with hm' | he'
      · exact (Finset.disjoint_left.mp hcd (hl (hh.end_mem he)) (hm' ▸ hj.outside)).elim
      · apply Finset.mem_union_left
        rcases Exc.mem_ends.mp he with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, he'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, he'⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have := Finset.card_union_le (P.atEnd p.x) (P.atEnd p.z)
  have := P.end_bound hd deg p.x
  have := P.end_bound hd deg p.z
  have := P.mid_bound hl p.mid
  omega

theorem Pairing.card_le : P.S.card ≤ E.card := by
  apply Finset.card_le_card_of_injOn (fun p : Exc => s(p.x,p.mid))
  · intro p hp; exact (P.legal p hp).sub (p.end_edge (by simp))
  · intro p hp q hq eq
    change s(p.x,p.mid) = s(q.x,q.mid) at eq
    exact P.owner hp hq (p.end_edge (a := p.x) (by simp)) (eq ▸ q.end_edge (by simp))

end E184.Wing
