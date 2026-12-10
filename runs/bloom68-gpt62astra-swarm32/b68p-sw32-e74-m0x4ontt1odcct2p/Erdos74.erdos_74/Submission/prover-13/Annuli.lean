import Submission.Cover
import Submission.Layer

/-! # Covers centered at edge deletion endpoints -/
open SimpleGraph
namespace Erdos74.Disproof
variable {V : Type*}

private noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

private lemma card_ends (F : Finset (Sym2 V)) : (ends F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

private lemma mem_ends {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) : x ∈ ends F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

/-- The endpoint set accumulates with the scale. -/
private noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (ends (E 0)) fun i s => s ∪ ends (E (i+1))

private theorem centers_succ (E : ℕ → Finset (Sym2 V)) (i : ℕ) : centers E i ⊆ centers E (i+1) := by
  classical
  exact Finset.subset_union_left

private theorem mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) :
    x ∈ centers E i := by
  classical
  cases i with
  | zero => exact mem_ends h
  | succ i => exact Finset.mem_union_right _ (mem_ends h)

private theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_ends (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (ends (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_ends _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

private def ball (G : SimpleGraph V) (T : Finset V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ T, ∃ p : G.Walk z x, p.length ≤ r}

private theorem center_ball (G : SimpleGraph V) {T : Finset V} {x : V} (hx : x ∈ T) (r : ℕ) :
    x ∈ ball G T r := ⟨x,hx,.nil,Nat.zero_le _⟩

private lemma truncate_from (G : SimpleGraph V) {T : Finset V} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ T) {x z : V}
    (p : G.Walk x z) (hz : z ∈ T) :
    ∃ a ∈ T, ∃ q : (G.deleteEdges E).Walk x a, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases hE : s(x,y) ∈ E
    · exact ⟨x, he hE, Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hz
      exact ⟨a, ha, Walk.cons (deleteEdges_adj.mpr ⟨h, hE⟩) q, by simpa using hq⟩

def L (i : ℕ) := 100*(i+2)^4

/-- Deleting `i` edges to remove all short odd closed walks at scale `L i`,
at every scale, forces a global 4-coloring. -/
theorem colorable_of_cuts (G : SimpleGraph V) (h : ∀ i, ∃ E : Finset (Sym2 V),
    E.card ≤ i ∧ ∀ x (w : (G.deleteEdges (E : Set _)).Walk x x), w.length ≤ L i → Even w.length) :
    G.Colorable 4 := by
  classical
  choose E hE hEven using h
  let C := fun i => ball G (centers E i) i
  have covered {i : ℕ} {x y : V} (he : s(x,y) ∈ E i) : x ∈ C i :=
    center_ball G (mem_centers he) _
  apply layer_colorable G C
  · rintro i x y ⟨z,hz,p,hp⟩ ha
    exact ⟨z, centers_succ _ _ hz, p.concat ha, by simpa using Nat.add_le_add_right hp 1⟩
  · have hz : centers E 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hE 0))
    have emp : C 0 = ∅ := by ext x; simp [C, ball, hz]
    rw [emp]
    exact .of_isEmpty _
  · intro i
    let T := centers E (i+1)
    let H := G.deleteEdges (↑(E i))
    let S := C (i+1) \ C i
    have hs {x y : V} (he : s(x,y) ∈ E i) : x ∈ T := centers_succ E i (mem_centers he)
    have small : T.card ≤ (i+1)*(i+2) := card_centers hE (i+1)
    have hbi : (H.induce S).IsBipartite := by
      apply covered_bipartite _ _ T (i+1) (L i)
      · intro x hx
        obtain ⟨z,hz,p,hp⟩ := hx.1
        obtain ⟨a,ha,q,hq⟩ := truncate_from G (↑(E i)) (@hs) p.reverse hz
        exact ⟨a,ha,q.reverse,by simpa using hq.trans (p.length_reverse.le.trans hp)⟩
      · calc _ ≤ (4*(i+1)+4)*((i+1)*(i+2)+1) := by gcongr
             _ ≤ L i := by dsimp [L]; ring_nf; omega
      · intro v p hp
        exact Nat.not_odd_iff_even.mpr (hEven _ v p hp)
    apply Colorable.of_hom _ hbi
    exact ⟨id, fun {x y} ha => deleteEdges_adj.mpr ⟨ha, fun hxy => x.prop.2 (covered hxy)⟩⟩
  · apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let i := p.length
    have avoid {z y : ((⋃ i, C i)ᶜ : Set V)} (he : s(z.val,y.val) ∈ E i) : False :=
      z.prop (Set.mem_iUnion.mpr ⟨i, covered he⟩)
    let φ : G.induce ((⋃ i, C i)ᶜ) →g G.deleteEdges ↑(E i) :=
      ⟨Subtype.val,fun {u v} ha => deleteEdges_adj.mpr ⟨ha,fun h => avoid (z := u) (y := v) h⟩⟩
    have hlen : (p.map φ).length ≤ L i := by
      rw [Walk.length_map]; change i ≤ L i; dsimp only [L]; ring_nf; omega
    simpa using hEven i _ (p.map φ) hlen

end Erdos74.Disproof
