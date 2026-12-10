import FormalConjecturesUtil

/-! Greedy packing with both spine exclusivity and per-vertex palette load bounds. -/

namespace E713.Packing
open Finset SimpleGraph Function
open scoped Classical

section Generic
variable {I E V : Type*} [Fintype I] [Fintype V]

noncomputable def load (S : Finset I) (W : I → Finset V) (z : V) : ℕ := (S.filter fun i ↦ z ∈ W i).card

omit [Fintype I] in
private theorem sum_load (S : Finset I) (W : I → Finset V) : ∑ z, load S W z = ∑ i ∈ S, (W i).card := by
  classical
  simp only [load, card_filter]
  rw [sum_comm]
  simp

theorem pack_generic (sp : I → E) (W : I → Finset V) (m b : ℕ) (hm : ∀ i, (W i).card ≤ m) :
    ∃ S : Finset I, Set.InjOn sp S ∧ (∀ z, load S W z ≤ b) ∧
      ∃ Q : Finset V, Q.card * b ≤ m * S.card ∧ ∀ p : I, sp p ∈ S.image sp ∨ ∃ z ∈ W p, z ∈ Q := by
  classical
  let ok (S : Finset I) := Set.InjOn sp S ∧ ∀ z, load S W z ≤ b
  obtain ⟨S,hSO,hmax⟩ := exists_max_image (univ.filter ok) Finset.card (by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩; simp [ok,load])
  have hS := (mem_filter.mp hSO).2
  let Q := univ.filter fun z ↦ load S W z = b
  refine ⟨S,hS.1,hS.2,Q,?_,?_⟩
  · calc
      Q.card * b = ∑ z ∈ Q, load S W z := by
        symm; calc
          _ = ∑ _ ∈ Q, b := sum_congr rfl fun z hz ↦ (mem_filter.mp hz).2
          _ = _ := by simp
      _ ≤ ∑ z, load S W z := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = _ := sum_load S W
      _ ≤ ∑ _ ∈ S, m := sum_le_sum fun i _ ↦ hm i
      _ = m * S.card := by simp [Nat.mul_comm]
  · intro p
    by_contra! h
    have hp : p ∉ S := fun hh ↦ h.1 (mem_image_of_mem _ hh)
    have hinj : Set.InjOn sp (↑(insert p S) : Set I) := by
      rw [coe_insert,Set.injOn_insert (by simpa using hp)]
      exact ⟨hS.1, fun ⟨i,hi,he⟩ ↦ h.1 (mem_image.mpr ⟨i,hi,he⟩)⟩
    have hload (z : V) : load (insert p S) W z ≤ b := by
      by_cases hz : z ∈ W p
      · have hn := h.2 z hz
        simp only [Q,mem_filter,mem_univ,true_and] at hn
        have h':=hS.2 z
        simp only [load,filter_insert, hz, if_pos] at *
        rw [card_insert_of_notMem (by simp [hp])]; omega
      · simpa [load,filter_insert,hz] using hS.2 z
    have hle := hmax (insert p S) (mem_filter.mpr ⟨mem_univ _, hinj, hload⟩)
    rw [card_insert_of_notMem hp] at hle; omega
end Generic

abbrev Raw (V : Type*) (s : ℕ) := (V × V) × (Fin s × Bool → V)

def Valid {V : Type*} (G : SimpleGraph V) {s : ℕ} (a : Raw V s) : Prop :=
  G.Adj a.1.1 a.1.2 ∧ Injective a.2 ∧
  (∀ t, a.2 t ≠ a.1.1 ∧ a.2 t ≠ a.1.2) ∧
  ∀ i : Fin s, G.Adj a.1.1 (a.2 (i,false)) ∧ G.Adj (a.2 (i,false)) (a.2 (i,true)) ∧ G.Adj (a.2 (i,true)) a.1.2

def Books {V : Type*} (G : SimpleGraph V) (s : ℕ) := { a : Raw V s // Valid G a }

noncomputable instance {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : Fintype (Books G s) := by
  classical dsimp [Books]; infer_instance

namespace Books
variable {V : Type*} {G : SimpleGraph V} {s : ℕ} (b : Books G s)
def spine : Sym2 V := s(b.1.1.1,b.1.1.2)
noncomputable def footprint : Finset V := insert b.1.1.1 (insert b.1.1.2 (univ.image b.1.2))
lemma spine_mem : b.spine ∈ G.edgeSet := b.2.1
lemma card_footprint : b.footprint.card ≤ 2*s+2 := by
  classical
  have h₁ := card_image_le (f:=b.1.2) (s:=univ)
  have h₂ := card_insert_le b.1.1.2 (univ.image b.1.2)
  have h₃ := card_insert_le b.1.1.1 (insert b.1.1.2 (univ.image b.1.2))
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h₁
  unfold footprint; omega

def ofLE {G' : SimpleGraph V} (h : G ≤ G') : Books G' s :=
 ⟨b.1, h b.2.1, b.2.2.1, b.2.2.2.1, fun i ↦ ⟨h (b.2.2.2.2 i).1, h (b.2.2.2.2 i).2.1, h (b.2.2.2.2 i).2.2⟩⟩
end Books

/-- Palette indexed by the edge set of a subgraph. Instances are non-induced
copies of the square book with a matching of `s` pages and injective labels. -/
structure Palette {V : Type*} [Fintype V] (G J : SimpleGraph V) (s B : ℕ) where
  pal : J.edgeSet → Books G s
  spine : ∀ e, (pal e).spine = e.val
  bound : ∀ v, (univ.filter (α:=J.edgeSet) (fun e ↦ v ∈ (pal e).footprint)).card ≤ B

section Fin
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem pack_or_delete (s K Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) :
    (∃ J : SimpleGraph V, J ≤ G ∧ K ≤ J.edgeFinset.card ∧ Nonempty (Palette G J s ((2*s+2)*Δ))) ∨
    (∃ R : SimpleGraph V, R ≤ G ∧ IsEmpty (Books R s) ∧ G.edgeFinset.card ≤ R.edgeFinset.card + 2*K) := by
  classical
  obtain ⟨S,hinj,hload,Q,hQ,hhit⟩ := pack_generic (Books.spine (G:=G) (s:=s)) Books.footprint (2*s+2) ((2*s+2)*Δ) Books.card_footprint
  let T := S.image Books.spine
  have hTe : ∀ e ∈ T, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨b,-,rfl⟩ := mem_image.mp he
    exact b.spine_mem
  have hcard : T.card = S.card := card_image_of_injOn hinj
  by_cases hK : K ≤ T.card
  · left
    let J : SimpleGraph V := fromEdgeSet T
    have jEdge : J.edgeSet = (T : Set (Sym2 V)) := by
      change (fromEdgeSet _).edgeSet = _
      rw [edgeSet_fromEdgeSet,sdiff_eq_left]; rw [Set.disjoint_left]
      intro e he; exact G.not_isDiag_of_mem_edgeSet (hTe _ he)
    have hJG : J ≤ G := edgeSet_subset_edgeSet.mp (by rw [jEdge]; exact fun _ he ↦ hTe _ he)
    refine ⟨J,hJG,?_,?_⟩
    · convert hK using 1
      congr 1; apply Finset.coe_injective; rwa [coe_edgeFinset]
    have pre (e : J.edgeSet) : ∃ b ∈ S, b.spine = e.val := by
      exact mem_image.mp ((Set.ext_iff.mp jEdge e.1).mp e.2)
    let p (e : J.edgeSet) := (pre e).choose
    have hpi : Injective p := by
      intro e₁ e₂ he; apply Subtype.ext
      rw [←(pre e₁).choose_spec.2, ←(pre e₂).choose_spec.2]; exact congrArg Books.spine he
    refine ⟨⟨p,fun e ↦ (pre e).choose_spec.2, fun v ↦ ?_⟩⟩
    apply le_trans _ (hload v)
    change _ ≤ (S.filter _).card
    apply card_le_card_of_injOn p
    · intro e he; exact mem_filter.mpr ⟨(pre e).choose_spec.1, (mem_filter.mp he).2⟩
    · exact hpi.injOn
  · right
    let Ebad := T ∪ Q.biUnion (fun z ↦ G.incidenceFinset z)
    let R := G.deleteEdges Ebad
    have hle : R ≤ G := G.deleteEdges_le Ebad
    have hbad : Ebad.card ≤ 2 * T.card := calc
      _ ≤ _ := card_union_le _ _
      _ ≤ T.card + ∑ z ∈ Q, (G.incidenceFinset z).card := by gcongr; exact card_biUnion_le
      _ ≤ T.card + Q.card*Δ := by
        rw [← sum_const_nat (m:=Δ) (s:=Q) (f:=fun _ ↦ Δ) (by simp)]
        gcongr with v; simpa using hdeg v
      _ ≤ 2*T.card := by
        have : Q.card*Δ ≤ S.card := by
          apply Nat.le_of_mul_le_mul_left (c:=2*s+2) _ (by omega)
          simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hQ
        omega
    refine ⟨R, hle, ⟨fun b ↦ ?_⟩, ?_⟩
    · let c := b.ofLE hle
      have hnot (u v : V) (hadj : R.Adj u v) : u ∉ Q ∧ v ∉ Q ∧ s(u,v) ∉ T := by
        have hs := deleteEdges_adj.mp hadj
        have aux (z : V) (hz : z ∈ s(u,v)) (h : z ∈ Q) : False := by
          apply hs.2; apply mem_union_right; apply mem_biUnion.mpr ⟨z,h,?_⟩
          rw [mem_incidenceFinset,mk'_mem_incidenceSet_iff]
          exact ⟨hs.1, by simpa using hz⟩
        exact ⟨aux u (by simp), aux v (by simp), fun h ↦ hs.2 (mem_union_left _ h)⟩
      rcases hhit c with hs | ⟨z,hz,hzQ⟩
      · apply (hnot _ _ b.2.1).2.2
        rcases (@Finset.mem_image _ _ (fun a b ↦ Classical.propDecidable (a=b)) _ _ _).mp hs with ⟨p,hp,he⟩
        exact mem_image.mpr ⟨p,hp,he⟩
      · rcases mem_insert.mp hz with rfl | hz
        · exact (hnot _ _ b.2.1).1 hzQ
        rcases mem_insert.mp hz with rfl | hz
        · exact (hnot _ _ b.2.1).2.1 hzQ
        rcases mem_image.mp hz with ⟨⟨i,p⟩,-,rfl⟩
        cases p
        · exact (hnot _ _ (b.2.2.2.2 i).1).2.1 hzQ
        · exact (hnot _ _ (b.2.2.2.2 i).2.2).1 hzQ
    · have h := edgeFinset_deleteEdges (G:=G) Ebad
      suffices #G.edgeFinset ≤ #(G.edgeFinset \ Ebad) + 2*K by
        convert this using 2; congr 1; apply Finset.coe_injective; simp only [coe_edgeFinset, R,coe_sdiff,edgeSet_deleteEdges]
      have := card_le_card (show G.edgeFinset ⊆ (G.edgeFinset \ Ebad) ∪ Ebad by simp)
      have := card_union_le (G.edgeFinset \ Ebad) Ebad
      omega
end Fin
end E713.Packing
