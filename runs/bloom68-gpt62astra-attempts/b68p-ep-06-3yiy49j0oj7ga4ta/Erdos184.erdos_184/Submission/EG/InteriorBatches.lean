import Submission.EG.InteriorExtend
import Submission.EG.InteriorSpokes

/-! # Singleton-path batches for one omitted colour -/
namespace EG.Interior

theorem mem_candidates {E : Edges ℕ} {U : Finset ℕ} {col : ℕ → Fin 3} {i : Fin 3} {z x : ℕ} :
    x ∈ candidates E U col i z ↔ x ∈ U ∧ s(z,x) ∈ E ∧ col x = i := by
  simp [candidates,adjIn,and_assoc]

/-- An end is charged either to an original path end there, or to a hub that
reserved this receiver. Each such hub occurs as an end on at most two paths. -/
private theorem endpoint_count {D : Finset (List ℕ)} {q : List ℕ → List ℕ} {H : Finset ℕ}
    {r : ℕ → Finset ℕ} {k : ℕ} (cap : ∀ z, (D.filter fun p => Hits p z).card ≤ 2)
    (load : ∀ x, (receivers H r x).card ≤ k)
    (charge : ∀ p ∈ D, ∀ x, first (q p) = x ∨ last (q p) = x →
      Hits p x ∨ ∃ z ∈ H, Hits p z ∧ x ∈ r z) (x : ℕ) :
    (D.filter fun p => first (q p) = x ∨ last (q p) = x).card ≤ 2 + 2 * k := by
  let A (z : ℕ) := D.filter fun p => Hits p z
  let T := receivers H r x
  have hs : (D.filter fun p => first (q p) = x ∨ last (q p) = x) ⊆ A x ∪ T.biUnion A := by
    intro p hp; obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    rcases charge p hp x he with h | ⟨z,hz,he,hx⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_filter.mpr ⟨hz,hx⟩,Finset.mem_filter.mpr ⟨hp,he⟩⟩)
  have hc : (T.biUnion A).card ≤ 2*k := calc
    _ ≤ ∑ z ∈ T, (A z).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, 2 := Finset.sum_le_sum fun z _ => cap z
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 (load x)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (cap x) hc))

theorem disjoint_four {α : Type*} [DecidableEq α] {A B C D : Finset α} (ac : Disjoint A C)
    (ad : Disjoint A D) (bc : Disjoint B C) (bd : Disjoint B D) : Disjoint (A ∪ B) (C ∪ D) :=
  Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨ac,ad⟩,
    Finset.disjoint_union_right.mpr ⟨bc,bd⟩⟩

/-- Coverage is sandwiched between the main graph and that graph plus all
reservations of this colour. The difference consists solely of actual spokes. -/
structure Colored (F : Edges ℕ) (U H : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3)
    (r : ℕ → Finset ℕ) (k : ℕ) (B : Finset Batch) : Prop where
  good : Batches B U col
  keep : F ⊆ batchEdges B
  sub : batchEdges B ⊆ F ∪ spokeEdges H r
  count : B.card ≤ (U ∪ H).card
  form : ∀ b ∈ B, b.paths.length = 1 ∧ b.color = i
  load : ∀ x, batchLoad B x ≤ 2 + 2 * k

theorem one_color {F E : Edges ℕ} {U H : Finset ℕ} {col : ℕ → Fin 3} {i : Fin 3}
    {r : ℕ → Finset ℕ} {k : ℕ} (hd : Disjoint U H) (hF : On F (verts U H col i))
    (hr : Rows H (candidates E U col i) k r) (hfree : Disjoint F (spokeEdges H r)) :
    ∃ B, Colored F U H col i r k B := by
  classical
  obtain ⟨D,paths,covers,apart,npaths,cap⟩ := exists_path_partition hF
  obtain ⟨t,ht⟩ := allocate_pairs cap hr.four
  let privateRow (p : List ℕ) (z : ℕ) := t z p
  have main_sub {p} (hp : p ∈ D) : pathEdges p ⊆ F := covers ▸ Finset.subset_biUnion_of_mem pathEdges hp
  have row_sub (p) {z} (hz : z ∈ H) : privateRow p z ⊆ r z := (ht z hz).sub p
  have private_sub (p) : spokeEdges H (privateRow p) ⊆ spokeEdges H r :=
    spokeEdges_mono fun _ hz => row_sub p hz
  have props {z x} (hz : z ∈ H) (hx : x ∈ r z) := mem_candidates.mp (hr.sub z hz hx)
  have hext (p : List ℕ) (hp : p ∈ D) : ∃ q, Extension U H col i (privateRow p) p q :=
    extend_one (paths p hp).1 (paths p hp).2.1 (paths p hp).2.2
      (fun z hz hh => (ht z hz).supply p (Finset.mem_filter.mpr ⟨hp,hh⟩)) fun _ hz _ hx =>
        let h := props hz (row_sub p hz hx); ⟨h.1,h.2.2⟩
  choose! q ext using hext
  let make (p : List ℕ) := single i (q p)
  have edge_sub (p) (hp : p ∈ D) : (make p).edges ⊆ F ∪ spokeEdges H r := by
    rw [show (make p).edges = _ from single_edges i (q p)]
    exact (ext p hp).sub.trans (Finset.union_subset_union (main_sub hp) (private_sub p))
  refine ⟨D.image make, ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · intro b hb; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb; exact (ext p hp).valid
  · intro b hb c hc hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hc
    have hn : p ≠ m := fun he => hne (congrArg make he)
    have hs : Disjoint (spokeEdges H (privateRow p)) (spokeEdges H (privateRow m)) :=
      spokeEdges_disjoint hd (fun _ hz _ hx => (props hz (row_sub p hz hx)).1)
        (fun z hz => (ht z hz).dj p m hn)
    change Disjoint (make p).edges (make m).edges
    rw [show (make p).edges = _ from single_edges i (q p),show (make m).edges = _ from single_edges i (q m)]
    exact (disjoint_four (apart hp hm hn) (hfree.mono (main_sub hp) (private_sub m))
      (hfree.symm.mono (private_sub p) (main_sub hm)) hs).mono (ext p hp).sub (ext m hm).sub
  · intro e he; obtain ⟨p,hp,hep⟩ := Finset.mem_biUnion.mp (covers ▸ he : e ∈ D.biUnion pathEdges)
    exact Finset.mem_biUnion.mpr ⟨make p, Finset.mem_image_of_mem _ hp,
      (single_edges i (q p)).symm ▸ (ext p hp).keep hep⟩
  · apply Finset.biUnion_subset.mpr
    intro b hb; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb; exact edge_sub p hp
  · exact Finset.card_image_le.trans (npaths.trans (Finset.card_filter_le ..))
  · intro b hb; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb; exact ⟨rfl,rfl⟩
  · intro x
    calc
      batchLoad (D.image make) x ≤ ∑ p ∈ D, (make p).load x :=
        Finset.sum_image_le_of_nonneg (g := make) (f := fun b => b.load x) fun _ _ => Nat.zero_le _
      _ = (D.filter fun p => first (q p) = x ∨ last (q p) = x).card := by
        simp only [make,single_load,Finset.card_filter]
      _ ≤ _ := endpoint_count cap hr.load (fun p hp x hx => by
        rcases (ext p hp).charge x hx with h | ⟨z,hz,hh,hr'⟩
        · exact Or.inl h
        · exact Or.inr ⟨z,hz,hh,row_sub p hz hr'⟩) x

end EG.Interior
