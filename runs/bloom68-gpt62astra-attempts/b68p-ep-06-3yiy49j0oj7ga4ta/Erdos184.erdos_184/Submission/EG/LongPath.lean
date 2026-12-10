import Submission.EG.DenseDefs
import Submission.EG.PathPartition

/-! Extracting an even segment, with prescribed side for both ends, from a
path partition. Length parameters for paths count **edges**. -/
namespace EG.Long

lemma path_cons (a b : ℕ) (l : List ℕ) :
    pathEdges (a :: b :: l) = insert s(a,b) (pathEdges (b :: l)) := by simp [pathEdges]

lemma path_ends {x y : ℕ} (l : List ℕ) : s(x,y) ∈ pathEdges l → x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      rw [path_cons]; intro h
      rcases Finset.mem_insert.mp h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

lemma path_card (l : List ℕ) (hn : l.Nodup) : (pathEdges l).card = l.length - 1 := by
  induction l with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      have hf : s(a,b) ∉ pathEdges (b :: l) := fun h => (List.nodup_cons.mp hn).1 (path_ends _ h).1
      rw [path_cons, Finset.card_insert_of_notMem hf, ih hn.of_cons]; simp

private lemma path_prefix {p l : List ℕ} (h : p <+: l) : pathEdges p ⊆ pathEdges l := by
  obtain ⟨t,rfl⟩ := h
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b p =>
      simp only [List.cons_append, path_cons]; exact Finset.insert_subset_insert _ ih

structure Segment (E : Edges ℕ) (X S : Finset ℕ) (L : ℕ) (p : List ℕ) : Prop where
  nodup : p.Nodup
  length_eq : p.length = L + 1
  vertices : p.toFinset ⊆ S
  start : first p ∈ X
  finish : last p ∈ X
  edges : pathEdges p ⊆ E

variable {E : Edges ℕ} {X Z S : Finset ℕ}

/-- Starting on the left side, advancing two edges returns to the left side. -/
private lemma even_prefix (h : Between E X Z) (hd : Disjoint X Z) (k a : ℕ) (l : List ℕ)
    (ha : a ∈ X) (he : pathEdges (a :: l) ⊆ E) (hl : 2*k ≤ l.length) :
    ∃ r : List ℕ, r <+: l ∧ r.length = 2*k ∧ last (a :: r) ∈ X := by
  induction k generalizing a l with
  | zero => exact ⟨[], List.nil_prefix, rfl, ha⟩
  | succ k ih =>
    obtain _ | ⟨b,l⟩ := l <;> [simp at hl; skip]
    obtain _ | ⟨c,l⟩ := l <;> [(simp at hl; omega); skip]
    have hab : s(a,b) ∈ E := he (by rw [path_cons]; exact Finset.mem_insert_self ..)
    have ht : pathEdges (b :: c :: l) ⊆ E := (Finset.subset_insert ..).trans (path_cons a b _ ▸ he)
    have hbc : s(b,c) ∈ E := ht (by rw [path_cons]; exact Finset.mem_insert_self ..)
    have hb := ((h _ _ hab).resolve_right (fun t => Finset.disjoint_left.mp hd ha t.1)).2
    have hc := ((h _ _ hbc).resolve_left (fun t => Finset.disjoint_left.mp hd t.1 hb)).2
    have ht' : pathEdges (c :: l) ⊆ E := (Finset.subset_insert ..).trans (path_cons b c _ ▸ ht)
    obtain ⟨r,hr,hlen,hend⟩ := ih c l hc ht' (by simp only [List.length_cons] at hl; omega)
    refine ⟨b :: c :: r, by simpa using hr, by simp [hlen]; omega, ?_⟩
    simpa [last] using hend

private lemma crop (h : Between E X Z) (hd : Disjoint X Z) (k a : ℕ) (l : List ℕ)
    (ha : a ∈ X) (hn : (a :: l).Nodup) (hs : (a :: l).toFinset ⊆ S)
    (he : pathEdges (a :: l) ⊆ E) (hl : 2*k ≤ l.length) :
    ∃ p, Segment E X S (2*k) p := by
  obtain ⟨r,hr,hlen,hend⟩ := even_prefix h hd k a l ha he hl
  have hp : a :: r <+: a :: l := by simpa using hr
  exact ⟨a :: r, hn.sublist hp.sublist, by simp [hlen],
    fun _ hx => hs (List.mem_toFinset.mpr (hp.subset (List.mem_toFinset.mp hx))),
    ha, hend, (path_prefix hp).trans he⟩

/-- More than `N * (2*k)` edges force a partition path with at least
`2*k+1` edges. At most the first edge has to be skipped to start in `X`. -/
theorem exists_segment {N k : ℕ} (h : Between E X Z) (hd : Disjoint X Z)
    (hon : On E S) (hS : S.card ≤ N) (he : N * (2*k) < E.card) :
    ∃ p, Segment E X S (2*k) p := by
  obtain ⟨D,hD,hunion,_,hcard,_⟩ := exists_path_partition hon
  have hex : ∃ l ∈ D, 2*k+2 ≤ l.length := by
    by_contra! hsmall
    have hc : E.card ≤ N*(2*k) := calc
      _ = (D.biUnion pathEdges).card := congrArg Finset.card hunion.symm
      _ ≤ ∑ l ∈ D, (pathEdges l).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ D, 2*k := Finset.sum_le_sum fun l hl => by
        rw [path_card l (hD l hl).1]; have := hsmall l hl; omega
      _ = D.card * (2*k) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hcard.trans hS)
    omega
  obtain ⟨l,hl,hlong⟩ := hex
  obtain ⟨hn,_,hs⟩ := hD l hl
  have hed : pathEdges l ⊆ E := hunion ▸ Finset.subset_biUnion_of_mem pathEdges hl
  obtain _ | ⟨a,l⟩ := l <;> [simp at hlong; skip]
  obtain _ | ⟨b,l⟩ := l <;> [simp at hlong; skip]
  have hab : s(a,b) ∈ E := hed (by rw [path_cons]; exact Finset.mem_insert_self ..)
  simp only [List.length_cons] at hlong
  rcases h _ _ hab with hab | hab
  · exact crop h hd k a (b :: l) hab.1 hn hs hed (by simp; omega)
  · exact crop h hd k b l hab.2 hn.of_cons
      (fun _ hx => hs (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))))
      ((Finset.subset_insert ..).trans (path_cons a b _ ▸ hed)) (by omega)

end EG.Long
