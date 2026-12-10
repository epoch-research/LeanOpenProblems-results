import Submission.RepairBasic

/-! Merging monochromatic edges into separated, size-controlled clusters. -/

open SimpleGraph
namespace E74.Repair
universe u
variable {V : Type u}

/-- Endpoint diameter, measured in the ambient graph. -/
def Compact (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  ∀ x ∈ ends F, ∀ y ∈ ends F, G.edist x y ≤ (16^F.card : ℕ)

/-- Two clusters whose buffered neighborhoods might touch. -/
def Close (G : SimpleGraph V) (A B : Finset (Sym2 V)) : Prop :=
  ∃ x ∈ ends A, ∃ y ∈ ends B,
    G.edist x y ≤ (16^A.card + 16^B.card + 1 : ℕ)

lemma compact_singleton [DecidableEq V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : Compact G {e} := by
  induction e using Sym2.inductionOn with | _ a b =>
    have hab : G.Adj a b := he
    intro x hx y hy
    simp only [ends, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left,
      Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · simp [edist_eq_one_iff_adj.mpr hab]
    · simp [edist_eq_one_iff_adj.mpr hab.symm]
    · simp

lemma compact_union [DecidableEq V] {G : SimpleGraph V} {A B : Finset (Sym2 V)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdis : Disjoint A B)
    (hCA : Compact G A) (hCB : Compact G B) (hclose : Close G A B) :
    Compact G (A ∪ B) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hclose
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdis
  have hnum := pow_merge (Finset.card_pos.mpr hA) (Finset.card_pos.mpr hB)
  have hcross : ∀ x ∈ ends A, ∀ y ∈ ends B,
      G.edist x y ≤ (16^(A.card+B.card) : ℕ) := by
    intro x hx y hy
    calc
      G.edist x y ≤ G.edist x p + G.edist p y := G.edist_triangle
      _ ≤ G.edist x p + (G.edist p q + G.edist q y) :=
        add_le_add le_rfl (G.edist_triangle (v := q))
      _ ≤ (16^A.card : ℕ) + ((16^A.card + 16^B.card + 1 : ℕ) + (16^B.card : ℕ)) :=
        add_le_add (hCA x hx p hp) (add_le_add hpq (hCB q hq y hy))
      _ ≤ (16^(A.card+B.card) : ℕ) := by
        norm_cast
        omega
  intro x hx y hy
  rw [hcard]
  rw [ends_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hCA x hx y hy).trans (by exact_mod_cast pow_mono (Nat.le_add_right _ _))
  · exact hcross x hx y hy
  · rw [G.edist_comm]; exact hcross y hy x hx
  · exact (hCB x hx y hy).trans (by exact_mod_cast pow_mono (Nat.le_add_left _ _))

structure Clustering (G : SimpleGraph V) (F : Finset (Sym2 V)) where
  parts : Finset (Finset (Sym2 V))
  nonempty : ∀ A ∈ parts, A.Nonempty
  cover : ∀ e, e ∈ F ↔ ∃ A ∈ parts, e ∈ A
  disjoint : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → Disjoint A B
  compact : ∀ A ∈ parts, Compact G A

lemma Clustering.subset {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (P : Clustering G F) {A : Finset (Sym2 V)} (hA : A ∈ P.parts) : A ⊆ F :=
  fun e he => (P.cover e).mpr ⟨A,hA,he⟩

noncomputable def discreteClusters {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet) : Clustering G F := by
  classical
  refine ⟨F.image (fun e => {e}), ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.singleton_nonempty e
  · intro e
    simp
  · intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
    simpa using (show a ≠ b by intro h; subst b; exact hne rfl)
  · intro A hA
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
    exact compact_singleton (hF e he)

noncomputable def Clustering.merge {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (P : Clustering G F) {A B : Finset (Sym2 V)} (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (hne : A ≠ B) (hc : Close G A B) : Clustering G F := by
  classical
  let Q := (P.parts.erase A).erase B
  have hQ {C : Finset (Sym2 V)} (hC : C ∈ Q) : C ∈ P.parts ∧ C ≠ A ∧ C ≠ B := by
    simpa [Q, and_assoc, and_left_comm, and_comm] using hC
  refine ⟨insert (A ∪ B) Q, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact (P.nonempty A hA).mono Finset.subset_union_left
    · exact P.nonempty C (hQ hC).1
  · intro e
    constructor
    · intro he
      obtain ⟨C,hC,heC⟩ := (P.cover e).mp he
      by_cases hCA : C = A
      · subst C
        exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left _ heC⟩
      by_cases hCB : C = B
      · subst C
        exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right _ heC⟩
      exact ⟨C, Finset.mem_insert_of_mem (by simp [Q,hCA,hCB,hC]), heC⟩
    · rintro ⟨C,hC,heC⟩
      rcases Finset.mem_insert.mp hC with rfl | hC
      · rcases Finset.mem_union.mp heC with heA | heB
        · exact P.subset hA heA
        · exact P.subset hB heB
      · exact P.subset (hQ hC).1 heC
  · intro C hC D hD hCD
    rcases Finset.mem_insert.mp hC with rfl | hC <;>
      rcases Finset.mem_insert.mp hD with rfl | hD
    · exact (hCD rfl).elim
    · exact Finset.disjoint_union_left.mpr
        ⟨P.disjoint A hA D (hQ hD).1 (hQ hD).2.1.symm,
         P.disjoint B hB D (hQ hD).1 (hQ hD).2.2.symm⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨P.disjoint C (hQ hC).1 A hA (hQ hC).2.1,
         P.disjoint C (hQ hC).1 B hB (hQ hC).2.2⟩
    · exact P.disjoint C (hQ hC).1 D (hQ hD).1 hCD
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact compact_union (P.nonempty A hA) (P.nonempty B hB) (P.disjoint A hA B hB hne)
        (P.compact A hA) (P.compact B hB) hc
    · exact P.compact C (hQ hC).1

lemma Clustering.merge_card_lt {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (P : Clustering G F) {A B : Finset (Sym2 V)} (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (hne : A ≠ B) (hc : Close G A B) :
    (P.merge hA hB hne hc).parts.card < P.parts.card := by
  classical
  have hB' : B ∈ P.parts.erase A := Finset.mem_erase.mpr ⟨hne.symm,hB⟩
  have h1 := Finset.card_erase_of_mem hA
  have h2 := Finset.card_erase_of_mem hB'
  have h3 := Finset.card_insert_le (A ∪ B) ((P.parts.erase A).erase B)
  change (insert (A ∪ B) ((P.parts.erase A).erase B)).card < _
  have hpos := Finset.card_pos.mpr ⟨B,hB'⟩
  omega

/-- The greedy merge process terminates in pairwise separated clusters. -/
lemma separated_clusters {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet) :
    ∃ P : Clustering G F, ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → ¬ Close G A B := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Clustering G F, P.parts.card = n :=
    ⟨_, discreteClusters hF, rfl⟩
  obtain ⟨P,hP⟩ := Nat.find_spec hex
  refine ⟨P, ?_⟩
  intro A hA B hB hne hc
  have hmin := Nat.find_min' hex (show ∃ Q : Clustering G F,
    Q.parts.card = (P.merge hA hB hne hc).parts.card from ⟨_,rfl⟩)
  have hlt := P.merge_card_lt hA hB hne hc
  omega

lemma not_close_disjoint {G : SimpleGraph V} {A B : Finset (Sym2 V)} (h : ¬ Close G A B) :
    Disjoint (near G (ends A) (16^A.card)) (near G (ends B) (16^B.card)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  apply h
  refine ⟨x,hx,y,hy,?_⟩
  calc
    G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
    _ ≤ (16^A.card : ℕ) + (16^B.card : ℕ) := by
      rw [G.edist_comm (u := z) (v := y)]; exact add_le_add hxz hyz
    _ ≤ (16^A.card + 16^B.card + 1 : ℕ) := by norm_cast; omega

lemma not_close_anticomplete {G : SimpleGraph V} {A B : Finset (Sym2 V)}
    (h : ¬ Close G A B) {x y : V}
    (hx : x ∈ near G (ends A) (16^A.card)) (hy : y ∈ near G (ends B) (16^B.card)) :
    ¬ G.Adj x y := by
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  intro hxy
  apply h
  refine ⟨a,ha,b,hb,?_⟩
  calc
    G.edist a b ≤ G.edist a x + G.edist x b := G.edist_triangle
    _ ≤ G.edist a x + (G.edist x y + G.edist y b) :=
      add_le_add le_rfl (G.edist_triangle (v := y))
    _ ≤ (16^A.card : ℕ) + (1 + (16^B.card : ℕ)) := by
      rw [edist_eq_one_iff_adj.mpr hxy, G.edist_comm (u := y) (v := b)]
      exact add_le_add hax (add_le_add le_rfl hby)
    _ = (16^A.card + 16^B.card + 1 : ℕ) := by norm_cast; omega

end E74.Repair
