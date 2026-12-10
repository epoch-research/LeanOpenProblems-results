import Submission.StreamEdges

/-! # Equality of mixed-stream key graphs from equality of ordered row profiles -/

namespace Erdos66.Stream.Configuration

open Finset ProductBernoulli KeyEdges ExactToGraph
noncomputable section

variable (C : Configuration) (j : ℕ → ℕ)
variable (R : ℕ × ℕ → Prop) (n : ℕ)

/-- Ordered, optionally retained multiplicity of a pair of concrete endpoint keys. -/
def rowWeight (k l : Key) : ℕ := by
  classical exact if R (k.stage,l.stage) then
    ((C.rawPairs k.stage l.stage n).filter fun z ↦ C.pairKey k.stage l.stage z = (k,l)).card else 0

private lemma sorted_pair_eq {a b c d : Key} (hab : a < b) (hcd : c < d)
    (h : ({a,b} : Finset Key) = {c,d}) : a=c ∧ b=d := by
  have ha := h ▸ (Finset.mem_insert_self .. : a ∈ ({a,b} : Finset Key))
  have hc := h.symm ▸ (Finset.mem_insert_self .. : c ∈ ({c,d} : Finset Key))
  have hb := h ▸ (mem_insert_of_mem (mem_singleton_self b) : b ∈ ({a,b} : Finset Key))
  simp only [mem_insert,mem_singleton] at ha hc hb
  rcases ha with h | h <;> rcases hc with h' | h' <;> rcases hb with h'' | h'' <;> constructor <;> order

/-- For distinct keys in canonical order, unordered multiplicity is precisely the
ordered multiplicity in their unique pair of physical stages. -/
theorem keyMult_pair (hj : C.ValidIndex j) (k l : Key) (hk : k < l) :
    C.keyMult j R n {k,l} = C.rowWeight R n k l := by
  classical
  let S := (C.directedSmall j R n).filter fun z ↦ C.repSupport j z = {k,l}
  have hh {z : ℕ × ℕ} (hz : z ∈ S) :
      j z.1 = k.stage ∧ j z.2 = l.stage ∧ C.keyAt j z.1 = k ∧ C.keyAt j z.2 = l := by
    rcases mem_filter.mp hz with ⟨hz,hp⟩
    have he := sorted_pair_eq (a := C.keyAt j z.1) (b := C.keyAt j z.2) (mem_filter.mp hz).2 hk hp
    exact ⟨congrArg Key.stage he.1,congrArg Key.stage he.2,he⟩
  change S.card = _
  rw [rowWeight]
  split_ifs with hr
  · congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨hi,hj',hk,hl⟩ := hh hz
      have hz' := (C.mem_rows ..).mp (mem_filter.mp (mem_filter.mp hz).1).1
      refine mem_filter.mpr ⟨mem_rawPairs.mpr ⟨hz'.1, hi ▸ hz'.2.1, hj' ▸ hz'.2.2.1⟩,?_⟩
      exact Prod.ext (by simpa [keyAt,pairKey,hi] using hk) (by simpa [keyAt,pairKey,hj'] using hl)
    · intro hz
      rcases mem_filter.mp hz with ⟨hz,he⟩
      rcases mem_rawPairs.mp hz with ⟨ha,hi,hj'⟩
      have h1 := hj _ _ hi
      have h2 := hj _ _ hj'
      have hk' : C.keyAt j z.1 = k := by rw [keyAt,h1]; exact congrArg Prod.fst he
      have hl' : C.keyAt j z.2 = l := by rw [keyAt,h2]; exact congrArg Prod.snd he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(C.mem_rows ..).mpr ?_,?_⟩,?_⟩
      · exact ⟨ha,h1.symm ▸ hi,h2.symm ▸ hj',by change R (j z.1,j z.2); simpa only [h1,h2] using hr⟩
      · change C.keyAt j z.1 < C.keyAt j z.2; rwa [hk',hl']
      · change ({C.keyAt j z.1,C.keyAt j z.2} : Finset Key) = {k,l}; rw [hk',hl']
  · apply Finset.card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    obtain ⟨h1,h2,_,_⟩ := hh hz
    have hr' : R (j z.1,j z.2) := ((C.mem_rows ..).mp (mem_filter.mp (mem_filter.mp hz).1).1).2.2.2
    exact hr (by simpa only [h1,h2] using hr')

private lemma keyMult_zero_of_size {e : Finset Key} (h : e.card ≠ 2) : C.keyMult j R n e = 0 := by
  by_contra! hh
  exact h (C.edge_size j R n ((C.mem_graphKeys_iff j R n).mpr (Nat.pos_of_ne_zero hh)))

/-- All three pieces needed in a `StageRisk` profile are constant whenever the
composed ordered row profiles are constant. -/
theorem graph_congr (hj : C.ValidIndex j) {m : ℕ} {R' : ℕ × ℕ → Prop}
    (h : ∀ k l : Key, k<l → C.rowWeight R n k l = C.rowWeight R' m k l) :
    C.graphKeys j R n = C.graphKeys j R' m ∧ C.keyMult j R n = C.keyMult j R' m ∧
      C.extra j R n = C.extra j R' m := by
  have hm : C.keyMult j R n = C.keyMult j R' m := by
    funext e
    by_cases he : e.card=2
    · obtain ⟨k,l,hn,rfl⟩ := card_eq_two.mp he
      rcases hn.lt_or_gt with hkl | hkl
      · rw [C.keyMult_pair j R n hj k l hkl,C.keyMult_pair j R' m hj k l hkl,h k l hkl]
      · rw [Finset.pair_comm,C.keyMult_pair j R n hj l k hkl,C.keyMult_pair j R' m hj l k hkl,h l k hkl]
    · rw [C.keyMult_zero_of_size j R n he,C.keyMult_zero_of_size j R' m he]
  refine ⟨?_,hm,?_⟩
  · ext e; rw [C.mem_graphKeys_iff,C.mem_graphKeys_iff,hm]
  · funext e; simp only [extra,hm]

/-- Version for the same stage predicate on the two targets; only retained stage
rows need to be profiled, with actual ordered key multiplicity. -/
theorem graph_congr_of_counts (hj : C.ValidIndex j) {m : ℕ}
    (h : ∀ k l : Key, k<l → R (k.stage,l.stage) →
      ((C.rawPairs k.stage l.stage n).filter fun z ↦ C.pairKey k.stage l.stage z = (k,l)).card =
        ((C.rawPairs k.stage l.stage m).filter fun z ↦ C.pairKey k.stage l.stage z = (k,l)).card) :
    C.graphKeys j R n = C.graphKeys j R m ∧ C.keyMult j R n = C.keyMult j R m ∧
      C.extra j R n = C.extra j R m := by
  apply C.graph_congr j R n hj
  intro k l hkl
  by_cases hr : R (k.stage,l.stage)
  · simpa only [rowWeight,if_pos hr] using h k l hkl hr
  · simp only [rowWeight,if_neg hr]

end
end Erdos66.Stream.Configuration
