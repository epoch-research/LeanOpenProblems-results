import Submission.EG.WedgePairs
import Submission.EG.WedgeBins

/-! The conflict set of a wedge is covered by the visitors of its three
vertices. Turn the nonempty fibres of a schedule into actual `Batch`es,
keeping the endpoint incidence count separate from the vertex conflict count. -/
namespace EG.Wedge

variable {A : Edges ℕ} {X Z U : Finset ℕ} {P : Finset (List ℕ)}

private theorem Shape.vertices {p : List ℕ} (h : Shape X Z p) : p.toFinset ⊆ X ∪ Z := by
  obtain ⟨a,ha,z,hz,b,hb,_,rfl⟩ := h
  simp [Finset.insert_subset_iff,ha,hz,hb]

/-- Even including the path itself, at most three degree bounds are spent. -/
theorem Packing.conflicts_le (h : Packing A X Z P) {d : ℕ}
    (hd : ∀ x ∈ X ∪ Z, (adjIn A x (X ∪ Z)).card ≤ d) (p) (hp : p ∈ P) :
    (conflicts P List.toFinset p).card ≤ 3*d := by
  let visitors (x : ℕ) := P.filter fun q => x ∈ q
  have hsub : conflicts P List.toFinset p ⊆ p.toFinset.biUnion visitors := by
    intro q hq; obtain ⟨hqP,hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hxp,hxq⟩ := Finset.not_disjoint_iff.mp hn
    exact Finset.mem_biUnion.mpr ⟨x,hxp,Finset.mem_filter.mpr ⟨hqP,List.mem_toFinset.mp hxq⟩⟩
  have hv : p.toFinset.card ≤ 3 := by
    obtain ⟨a,_,z,_,b,_,_,rfl⟩ := h.shape p hp
    exact List.toFinset_card_le [a,z,b]
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ p.toFinset, (visitors x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ p.toFinset, d := Finset.sum_le_sum fun x hx =>
      (h.visits_le x).trans (hd x ((h.shape p hp).vertices hx))
    _ ≤ 3*d := by simpa using Nat.mul_le_mul_right d hv

variable {k w : ℕ} {c : List ℕ → Fin k} {i : Fin 3} {col : ℕ → Fin 3}

private noncomputable def bin (P : Finset (List ℕ)) (c : List ℕ → Fin k) (i : Fin 3) (j : Fin k) : Batch :=
  ⟨(fiber P c j).toList,i⟩

private theorem mem_bin {p : List ℕ} {j : Fin k} :
    p ∈ (bin P c i j).paths ↔ p ∈ P ∧ c p = j := by simp [bin,fiber]

private theorem mem_bin_edges {e : Sym2 ℕ} {j : Fin k} :
    e ∈ (bin P c i j).edges ↔ ∃ p ∈ P, c p = j ∧ e ∈ pathEdges p := by
  simp [bin,Batch.edges,fiber,Finset.mem_biUnion,and_assoc]

private theorem bin_valid (h : Packing A X Z P) (hs : Schedule P List.toFinset c w)
    (hcol : ∀ x ∈ X, col x ≠ i) (hX : X ⊆ U) (hUZ : Disjoint U Z) {j : Fin k}
    (hj : j ∈ P.image c) : (bin P c i j).valid U col := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨p,hp,hj⟩ := Finset.mem_image.mp hj
    have hm : p ∈ (bin P c i j).paths := mem_bin.mpr ⟨hp,hj⟩
    intro he; rw [he] at hm; exact List.not_mem_nil hm
  · intro p hp
    obtain ⟨a,ha,z,hz,b,hb,hab,rfl⟩ := h.shape p (mem_bin.mp hp).1
    have haz := Finset.disjoint_iff_ne.mp hUZ a (hX ha) z hz
    have hzb := (Finset.disjoint_iff_ne.mp hUZ b (hX hb) z hz).symm
    exact ⟨by simp [haz,hab,hzb],by simp,hX ha,hX hb⟩
  · apply (fiber P c j).nodup_toList.pairwise_of_forall_ne
    intro p hp q hq hn
    exact hs.sep j (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hn
  · intro p hp x hxp hxU hci
    have hx := (h.shape p (mem_bin.mp hp).1).vertices (List.mem_toFinset.mpr hxp)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hcol x hx hci).elim
    · exact (Finset.disjoint_left.mp hUZ hxU hx).elim

private theorem bin_load (j : Fin k) (x : ℕ) :
    (bin P c i j).load x = (fiber (P.filter fun p => first p = x ∨ last p = x) c j).card := by
  have he := (fiber P c j).nodup_toList.card_eq_countP (P := fun p => first p = x ∨ last p = x)
  rw [Finset.toList_toFinset,List.countP_eq_length_filter] at he
  change ((fiber P c j).toList.filter _).length = _
  rw [← he]; congr 1; ext p; simp [fiber,and_right_comm,and_assoc]

/-- Bounds before taking ambient powers; the paths in the bins account for
exactly the prescribed edge union. -/
structure Grouped (P : Finset (List ℕ)) (U : Finset ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) (k w : ℕ) : Prop where
  good : Batches B U col
  edges : batchEdges B = P.biUnion pathEdges
  nbat : B.card ≤ k
  calls : batchCalls B ≤ P.card
  width : ∀ b ∈ B, b.paths.length ≤ w
  load : ∀ x, batchLoad B x ≤ (P.filter fun p => first p = x ∨ last p = x).card

theorem group_schedule (h : Packing A X Z P) (hs : Schedule P List.toFinset c w)
    (hcol : ∀ x ∈ X, col x ≠ i) (hX : X ⊆ U) (hUZ : Disjoint U Z) :
    ∃ B, Grouped P U col B k w := by
  classical
  let I := P.image c
  let make := bin P c i
  refine ⟨I.image make,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · constructor
    · intro b hb; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact bin_valid h hs hcol hX hUZ hj
    · intro b hb b' hb' hne
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb'
      apply Finset.disjoint_left.mpr; intro e he he'
      obtain ⟨p,hp,hpj,hep⟩ := mem_bin_edges.mp he
      obtain ⟨q,hq,hql,heq⟩ := mem_bin_edges.mp he'
      have hpq : p ≠ q := fun eq => hne (congrArg make (hpj.symm.trans ((congrArg c eq).trans hql)))
      exact Finset.disjoint_left.mp (h.dj hp hq hpq) hep heq
  · ext e; constructor
    · intro he; obtain ⟨b,hb,heb⟩ := Finset.mem_biUnion.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨p,hp,_,hep⟩ := mem_bin_edges.mp heb
      exact Finset.mem_biUnion.mpr ⟨p,hp,hep⟩
    · intro he; obtain ⟨p,hp,hep⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨make (c p),Finset.mem_image_of_mem _ (Finset.mem_image_of_mem c hp),
        mem_bin_edges.mpr ⟨p,hp,rfl,hep⟩⟩
  · exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ I)
  · calc
      batchCalls (I.image make) ≤ ∑ j ∈ I, (make j).paths.length :=
        Finset.sum_image_le_of_nonneg (g := make) (f := fun b => b.paths.length) (fun _ _ => Nat.zero_le _)
      _ = ∑ j ∈ I, (fiber P c j).card := by simp [make,bin]
      _ = _ := (Finset.card_eq_sum_card_image c P).symm
  · intro b hb; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    simpa [make,bin] using hs.width j
  · intro x
    calc
      batchLoad (I.image make) x ≤ ∑ j ∈ I, (make j).load x :=
        Finset.sum_image_le_of_nonneg (g := make) (f := fun b => b.load x) (fun _ _ => Nat.zero_le _)
      _ = ∑ j ∈ I, (fiber (P.filter fun p => first p = x ∨ last p = x) c j).card :=
        Finset.sum_congr rfl (fun j _ => bin_load j x)
      _ ≤ (P.filter fun p => first p = x ∨ last p = x).card := by
        unfold fiber; rw [Finset.sum_card_fiberwise_eq_card_filter]; exact Finset.card_filter_le ..

end EG.Wedge
