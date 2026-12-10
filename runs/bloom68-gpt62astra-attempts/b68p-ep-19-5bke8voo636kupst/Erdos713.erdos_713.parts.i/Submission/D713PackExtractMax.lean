import Submission.D713RouteDensity

/-! A deterministic capped packing, and the cost of making its remainder free.
Works for any fixed graph without isolated vertices. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Extract
open Finset SimpleGraph Function D713.Route
open scoped Classical
noncomputable section
variable {R V : Type*} [Fintype R]

def through (P : Finset (R → V)) (x : V) := P.filter fun f ↦ x ∈ Set.range f

def used (J : SimpleGraph R) (f : R → V) := J.edgeFinset.image (Sym2.map f)

theorem mem_used {J : SimpleGraph R} {f : R → V} {i j : R} (h : J.Adj i j) :
    s(f i, f j) ∈ used J f := mem_image_of_mem (Sym2.map f) (show s(i,j) ∈ J.edgeFinset from J.mem_edgeFinset.mpr h)

structure Capped (J : SimpleGraph R) (G : SimpleGraph V) (b : ℕ) (P : Finset (R → V)) : Prop where
  inj : ∀ f ∈ P, Injective f
  legal : ∀ f ∈ P, ∀ i j, J.Adj i j → G.Adj (f i) (f j)
  sep : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → Disjoint (used J f) (used J g)
  cap : ∀ x, (through P x).card ≤ b


/-- Total incidence budget of a tuple family, even with repeated names. -/
theorem incidence_bound (P : Finset (R → V)) (S : Finset V) :
    ∑ x ∈ S, (through P x).card ≤ P.card * Fintype.card R := by
  have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (x : V) (f : R → V) ↦ x ∈ Set.range f) (s := S) (t := P)
  unfold bipartiteAbove bipartiteBelow at swap
  calc _ = ∑ f ∈ P, (S.filter fun x ↦ x ∈ Set.range f).card := swap
       _ ≤ ∑ _f ∈ P, Fintype.card R := sum_le_sum fun f _ ↦
         (card_le_card (show S.filter (fun x ↦ x ∈ Set.range f) ⊆ univ.image f by
           intro x hx; obtain ⟨i,rfl⟩ := (mem_filter.mp hx).2; exact mem_image_of_mem _ (mem_univ _))).trans (card_image_le.trans_eq card_univ)
       _ = _ := by simp

variable [Fintype V]

theorem row_univ_eq (G : SimpleGraph V) (x : V) : row G univ x = G.neighborFinset x := by
  ext; simp [row]

theorem cut_univ_eq (G : SimpleGraph V) : cut G univ univ = 2*G.edgeFinset.card := by
  simp [cut,row_univ_eq,G.sum_degrees_eq_twice_card_edges]

/-- The leftover graph deletes all used edges, and isolates every name which
has reached capacity. A surviving copy could otherwise be added. -/
theorem capped_remainder [Nonempty R] (J : SimpleGraph R) (active : ∀ i, ∃ j, J.Adj i j)
    (G : SimpleGraph V) (b : ℕ) :
    ∃ P : Finset (R → V), Capped J G b P ∧ ∃ S : Finset V, S.card*b ≤ P.card * Fintype.card R ∧
      ∃ K ≤ G, J.Free K ∧ G.edgeFinset.card ≤ K.edgeFinset.card + J.edgeFinset.card * P.card + cut G univ S := by
  classical
  let all := (univ : Finset (Finset (R → V))).filter (Capped J G b)
  have emp : (∅ : Finset (R → V)) ∈ all := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; constructor <;> simp [through]
  obtain ⟨P,hall,hmax⟩ := all.exists_max_image Finset.card ⟨∅,emp⟩
  have hP := (mem_filter.mp hall).2
  let S := univ.filter fun x ↦ b ≤ (through P x).card
  have hS : S.card*b ≤ P.card*Fintype.card R := calc
    _ = ∑ _x ∈ S, b := by simp
    _ ≤ _ := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
    _ ≤ _ := incidence_bound P S
  let E := P.biUnion (used J)
  let T := S.biUnion (fun x ↦ G.incidenceFinset x)
  obtain ⟨K,hK⟩ : ∃ K : SimpleGraph V, K = G.deleteEdges (↑(E ∪ T) : Set (Sym2 V)) := ⟨_,rfl⟩
  have le : K ≤ G := hK ▸ G.deleteEdges_le _
  have costE : E.card ≤ J.edgeFinset.card * P.card := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _f ∈ P, J.edgeFinset.card := sum_le_sum fun _ _ ↦ card_image_le
    _ = _ := by simp [mul_comm]
  have costT : T.card ≤ cut G univ S := by
    rw [cut_comm,cut]; apply card_biUnion_le.trans_eq
    simp [row_univ_eq]
  refine ⟨P,hP,S,hS,K,le,?_,?_⟩
  · rintro ⟨c⟩
    let f : R → V := c
    have adj {i j} (h : J.Adj i j) : K.Adj (f i) (f j) := c.toHom.map_rel' h
    have outside {i j} (h : J.Adj i j) : s(f i,f j) ∉ E ∪ T := (deleteEdges_adj.mp (hK ▸ adj h)).2
    have disj (g) (hg : g ∈ P) : Disjoint (used J f) (used J g) := by
      apply Finset.disjoint_left.mpr; intro e he he'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      induction a using Sym2.ind with | _ i j =>
        exact outside (J.mem_edgeFinset.mp ha) (mem_union_left _ (mem_biUnion.mpr ⟨g,hg,he'⟩))
    have off (i) : f i ∉ S := by
      intro hi; obtain ⟨j,hij⟩ := active i
      apply outside hij (mem_union_right _ (mem_biUnion.mpr ⟨f i,hi,?_⟩))
      exact (G.mem_incidenceFinset _ _).mpr ((G.mk'_mem_incidenceSet_iff).mpr ⟨le (adj hij), Or.inl rfl⟩)
    have fresh : f ∉ P := by
      intro hf; obtain ⟨j,hij⟩ := active (Classical.arbitrary R)
      exact Finset.disjoint_left.mp (disj f hf) (mem_used hij) (mem_used hij)
    have good : Capped J G b (insert f P) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro g hg; rcases mem_insert.mp hg with rfl|hg; exact c.injective; exact hP.inj _ hg
      · intro g hg; rcases mem_insert.mp hg with rfl|hg; exact fun _ _ h ↦ le (adj h); exact hP.legal _ hg
      · intro g hg h hh ne; rcases mem_insert.mp hg with rfl|hg <;> rcases mem_insert.mp hh with rfl|hh
        · exact (ne rfl).elim
        · exact disj _ hh
        · exact (disj _ hg).symm
        · exact hP.sep _ hg _ hh ne
      · intro x; by_cases hx : x ∈ Set.range f
        · obtain ⟨i,rfl⟩ := hx
          have hlt : (through P (f i)).card < b := not_le.mp fun he ↦ off i (mem_filter.mpr ⟨mem_univ _,he⟩)
          have eqn : through (insert f P) (f i) = insert f (through P (f i)) := by
            simp only [through,filter_insert]; rw [if_pos (show f i ∈ Set.range f from ⟨i,rfl⟩)]
          rw [eqn]; exact (card_insert_le ..).trans hlt
        · simpa only [through,filter_insert,if_neg hx] using hP.cap x
    have hh := hmax (insert f P) (mem_filter.mpr ⟨mem_univ _,good⟩)
    rw [card_insert_of_notMem fresh] at hh; omega
  · have loss : G.edgeFinset.card ≤ K.edgeFinset.card + (E ∪ T).card := by
      rw [hK,edgeFinset_deleteEdges]; exact card_le_card_sdiff_add_card
    apply loss.trans
    rw [add_assoc]
    exact Nat.add_le_add_left ((card_union_le E T).trans (Nat.add_le_add costE costT)) _

end
end D713.Pack.Extract
