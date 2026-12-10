import Submission.BatchesPair

/-! Counting the neighbors of a fan in its ordered type. Terminal uses inject
into the neighbor set, independently of which end of a fan is the terminal. -/

open SimpleGraph
open scoped Classical
namespace Weighted184.Batches
noncomputable section
universe u
variable {V : Type u} [Fintype V] {F : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}
  {P : Finset (Fan V)} {R : Finset (Sym2 V)} {label : V → Finset V} {D : ℕ}

omit [Fintype V] in
theorem terminalEdge {f : Fan V} {v : V} (hv : f.a = v ∨ f.b = v) : s(v,f.m) ∈ f.edges := by
  rcases hv with rfl | rfl
  · simp [Fan.edges]
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap)

/-- Counts both terminal roles together; applicable before and after orientation. -/
theorem terminalBound {ι : Type*} (s : Finset ι) (f : ι → Fan V)
    (hed : ∀ i ∈ s, F.Adj (f i).a (f i).m ∧ F.Adj (f i).m (f i).b)
    (hT : ∀ i ∈ s, (f i).a ∈ T ∧ (f i).b ∈ T)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).edges (f j).edges)
    (hD : ∀ v ∈ T, F.degree v ≤ D) (v : V) :
    (s.filter (fun i => (f i).a = v ∨ (f i).b = v)).card ≤ D := by
  classical
  by_cases hv : v ∈ T
  · refine le_trans ?_ (hD v hv)
    change _ ≤ (F.neighborFinset v).card
    apply Finset.card_le_card_of_injOn (fun i => (f i).m)
    · intro i hi
      obtain ⟨hi,ha | hb⟩ := Finset.mem_filter.mp hi
      · exact (F.mem_neighborFinset ..).mpr (ha ▸ (hed i hi).1)
      · exact (F.mem_neighborFinset ..).mpr (hb ▸ (hed i hi).2.symm)
    · intro i hi j hj he
      obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hpj⟩ := Finset.mem_filter.mp hj
      by_contra hn
      apply Finset.disjoint_left.mp (hdis _ hi _ hj hn) (terminalEdge hpi)
      change (f i).m = (f j).m at he
      rw [he]
      exact terminalEdge hpj
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro i hi he
      rcases he with ha | hb
      · exact hv (ha ▸ (hT i hi).1)
      · exact hv (hb ▸ (hT i hi).2)

theorem stock_card (H : Stock F T parts P R label) : P.card ≤ F.edgeFinset.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun f => s(f.a,f.m))
  · intro f hf
    exact F.mem_edgeFinset.mpr (H.adj f hf).1
  · intro f hf g hg he
    by_contra hne
    apply Finset.disjoint_left.mp (H.fresh _ hf _ hg hne) (terminalEdge (Or.inl rfl))
    change s(f.a,f.m) = s(g.a,g.m) at he
    rw [he]
    exact terminalEdge (Or.inl rfl)

def kind (label : V → Finset V) (f : Fan V) := (label f.a, label f.b)
def pile (P : Finset (Fan V)) (label : V → Finset V) (t : Finset V × Finset V) :=
  P.filter fun f => kind label f = t

/-- The extra `1` is allowed for all types (including pure ones). -/
def cap (D : ℕ) (t : Finset V × Finset V) := 3 * (D + 1 + if t.1 = t.2 then t.1.card else 0)

theorem conflicts (H : Stock F T parts P R label) (hD : ∀ v ∈ T, F.degree v ≤ D)
    (t : Finset V × Finset V) (f : Fan V) :
    ((pile P label t).filter (fun g => ¬Disjoint f.verts g.verts)).card ≤ cap D t := by
  classical
  let s := pile P label t
  have sub : s ⊆ P := Finset.filter_subset ..
  have typed (g) (hg : g ∈ s) : label g.a = t.1 ∧ label g.b = t.2 := by
    have he := (Finset.mem_filter.mp hg).2
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have bound (v : V) : (s.filter fun g => v ∈ g.verts).card ≤
      D + 1 + (if t.1 = t.2 then t.1.card else 0) := by
    have he := terminalBound (F := F) s id
      (fun g hg => ⟨(H.adj g (sub hg)).1,(H.adj g (sub hg)).2.1⟩)
      (fun g hg => H.ends g (sub hg)) (fun g hg j hj => H.fresh g (sub hg) j (sub hj)) hD v
    change (s.filter fun g => g.a = v ∨ g.b = v).card ≤ D at he
    let mid := s.filter fun g => g.m = v
    have hm : mid.card ≤ 1 + (if t.1 = t.2 then t.1.card else 0) := by
      by_cases hp : t.1 = t.2
      · rw [if_pos hp]
        suffices mid.card ≤ t.1.card by omega
        apply Finset.card_le_card_of_injOn Fan.a
        · intro g hg
          obtain ⟨hg,_⟩ := Finset.mem_filter.mp hg
          exact (typed g hg).1 ▸ (H.labels _ (H.ends _ (sub hg)).1).2
        · intro g hg j hj ha
          obtain ⟨hg,hgm⟩ := Finset.mem_filter.mp hg
          obtain ⟨hj,hjm⟩ := Finset.mem_filter.mp hj
          by_contra hn
          apply Finset.disjoint_left.mp (H.fresh _ (sub hg) _ (sub hj) hn) (terminalEdge (Or.inl rfl))
          rw [ha,hgm,← hjm]
          exact terminalEdge (Or.inl rfl)
      · rw [if_neg hp,add_zero,Finset.card_le_one]
        intro g hg j hj
        obtain ⟨hg,hgm⟩ := Finset.mem_filter.mp hg
        obtain ⟨hj,hjm⟩ := Finset.mem_filter.mp hj
        have ht := typed g hg
        have hu := typed j hj
        exact H.mixed g (sub hg) j (sub hj) (by rwa [ht.1,ht.2]) (by rwa [hu.1,hu.2])
          (hgm.trans hjm.symm) (ht.1.trans hu.1.symm)
    have inc : (s.filter fun g => v ∈ g.verts) ⊆ (s.filter fun g => g.a = v ∨ g.b = v) ∪ mid := by
      intro g hg
      obtain ⟨hgs,hv⟩ := Finset.mem_filter.mp hg
      simp only [Fan.verts,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [mid,hgs]
    have := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
    omega
  let atV (v : V) := s.filter (fun g => v ∈ g.verts)
  have inc : (s.filter fun g => ¬ Disjoint f.verts g.verts) ⊆ f.verts.biUnion atV := by
    intro g hg
    obtain ⟨hg,hn⟩ := Finset.mem_filter.mp hg
    obtain ⟨v,hv,hg'⟩ := Finset.not_disjoint_iff.mp hn
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hg,hg'⟩⟩
  have h3 : f.verts.card ≤ 3 := Finset.card_le_three
  calc
    _ ≤ (f.verts.biUnion atV).card := Finset.card_le_card inc
    _ ≤ ∑ v ∈ f.verts, (atV v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ f.verts, (D + 1 + if t.1 = t.2 then t.1.card else 0) :=
      Finset.sum_le_sum fun v _ => bound v
    _ ≤ cap D t := by simpa [cap] using Nat.mul_le_mul_right (D + 1 + if t.1 = t.2 then t.1.card else 0) h3

end
end Weighted184.Batches
