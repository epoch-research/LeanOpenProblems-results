import Submission.EG.LongGraph
import Submission.EG.LongLoad
import Submission.EG.LongPath

/-! A maximal vertex-disjoint batch. Maximality is obtained by maximizing the
size of the *covered vertex set* in a finite powerset. Only the path edges,
not the whole incident edge cover used in the estimate, are spent. -/
namespace EG.Long

private def vertices (ps : List (List ℕ)) := ps.toFinset.biUnion List.toFinset

private structure Packing (E : Edges ℕ) (X S : Finset ℕ) (L : ℕ) (ps : List (List ℕ)) : Prop where
  seg : ∀ p ∈ ps, Segment E X S L p
  sep : ps.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)

private lemma union_count {α β : Type*} [DecidableEq α] [DecidableEq β] {ps : List α}
    (f : α → Finset β) {r : ℕ} (hs : ps.Pairwise fun p q => Disjoint (f p) (f q))
    (hc : ∀ p ∈ ps, (f p).card = r) : (ps.toFinset.biUnion f).card = ps.length*r := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hs
    have hdis : Disjoint (f p) (ps.toFinset.biUnion f) := by
      apply Finset.disjoint_left.mpr; intro x hx h'
      obtain ⟨q,hq,hxq⟩ := Finset.mem_biUnion.mp h'
      exact Finset.disjoint_left.mp (hd _ (List.mem_toFinset.mp hq)) hx hxq
    rw [List.toFinset_cons, Finset.biUnion_insert, Finset.card_union_of_disjoint hdis,
      ih ht (fun q hq => hc q (by simp [hq])), hc p (by simp), List.length_cons, Nat.succ_mul]; omega

private lemma edge_disjoint {p q : List ℕ} (h : Disjoint p.toFinset q.toFinset) :
    Disjoint (pathEdges p) (pathEdges q) := by
  apply Finset.disjoint_left.mpr; intro e; induction e using Sym2.ind with | _ x y =>
    intro hp hq; exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr (path_ends p hp).1)
      (List.mem_toFinset.mpr (path_ends q hq).1)

variable {E : Edges ℕ} {X Z U : Finset ℕ} {N k : ℕ}

private lemma maximal_packing (hb : Between E X Z) (hd : Disjoint X Z) (hS : (X ∪ Z).card ≤ N) :
    ∃ ps, Packing E X (X ∪ Z) (2*k) ps ∧ (induced E ((X ∪ Z) \ vertices ps)).card ≤ N*(2*k) := by
  classical
  let S := X ∪ Z
  let C := S.powerset.filter fun T => ∃ ps, Packing E X S (2*k) ps ∧ vertices ps = T
  have hc : ∅ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    [], ⟨by simp, by simp⟩, by simp [vertices]⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image C Finset.card ⟨_,hc⟩
  obtain ⟨hTS,ps,hps,rfl⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hTS
  refine ⟨ps,hps,?_⟩
  by_contra! hbig
  let J := induced E (S \ vertices ps)
  have hj : J ⊆ E := Finset.inter_subset_left
  have hon : On J (S \ vertices ps) := by
    intro x y he; exact ⟨(mem_restrict.mp he).2.1,(mem_restrict.mp he).2.2,(on_between hb hd _ _ (hj he)).2.2⟩
  obtain ⟨p,hp⟩ := exists_segment (fun x y he => hb x y (hj he)) hd hon
    ((Finset.card_le_card Finset.sdiff_subset).trans hS) hbig
  have hV : p.toFinset ⊆ S := hp.vertices.trans Finset.sdiff_subset
  have hpS : Segment E X S (2*k) p := { hp with vertices := hV, edges := hp.edges.trans hj }
  have hdV : Disjoint p.toFinset (vertices ps) :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hp.vertices hx)).2
  have hnew : Packing E X S (2*k) (p :: ps) := by
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hps.sep⟩⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact hpS
      · exact hps.seg q hq
    · intro q hq; exact hdV.mono_right (Finset.subset_biUnion_of_mem _ (List.mem_toFinset.mpr hq))
  have hin : p.toFinset ∪ vertices ps ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.union_subset hV hsub),p :: ps,hnew,by simp [vertices]⟩
  have hm := hmax _ hin
  rw [Finset.card_union_of_disjoint hdV, List.toFinset_card_of_nodup hp.nodup, hp.length_eq] at hm
  omega

/-- Data supplied to the batch iteration; the denominator of the relative
gain is `8*K`, for a graph of maximum degree at most `2*K`. -/
structure BatchStep (E : Edges ℕ) (X U : Finset ℕ) (col : ℕ → Fin 3) (N L : ℕ) (K : ℝ)
    (b : Batch) : Prop where
  valid : b.valid U col
  sub : b.edges ⊆ E
  count : b.edges.card = b.paths.length * L
  width : b.paths.length * (L+1) ≤ N
  load_le : ∀ x, b.load x ≤ 1
  off : ∀ x ∉ X, b.load x = 0
  gain : (E.card : ℝ) ≤ 8*K*(b.edges.card : ℝ)

theorem exists_batch {K : ℝ} (hk : 0 < k) (hK : 0 ≤ K) {col : ℕ → Fin 3} {i : Fin 3}
    (hcol : ∀ x ∈ X, col x ≠ i) (hX : X ⊆ U) (hUZ : Disjoint U Z) (hN : (X ∪ Z).card ≤ N)
    (hb : Between E X Z) (hdeg : MaxDeg E (X ∪ Z) (2*K)) (hbig : 2*(N*(2*k)) < E.card) :
    ∃ b, BatchStep E X U col N (2*k) K b := by
  classical
  obtain ⟨ps,hps,hsmall⟩ := maximal_packing hb (hUZ.mono_left hX) hN (k := k)
  let b : Batch := ⟨ps,i⟩
  have hv : vertices ps ⊆ X ∪ Z := by
    intro x hx; obtain ⟨p,hp,hxp⟩ := Finset.mem_biUnion.mp hx
    exact (hps.seg _ (List.mem_toFinset.mp hp)).vertices hxp
  have cv : (vertices ps).card = ps.length*(2*k+1) := union_count _ hps.sep
    (fun p hp => (List.toFinset_card_of_nodup (hps.seg p hp).nodup).trans (hps.seg p hp).length_eq)
  have ce : b.edges.card = ps.length*(2*k) := union_count _ (hps.sep.imp fun hab => edge_disjoint hab)
    (fun p hp => by rw [path_card _ (hps.seg p hp).nodup, (hps.seg p hp).length_eq]; simp)
  have hc := delete_cost (on_between hb (hUZ.mono_left hX)) hdeg hv
  have hratio : (vertices ps).card ≤ 2*b.edges.card := by
    rw [cv,ce,Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hgain : (E.card : ℝ) ≤ 8*K*(b.edges.card : ℝ) := by
    have h₁ : ((induced E ((X ∪ Z) \ vertices ps)).card : ℝ) ≤ (N*(2*k) : ℕ) := by exact_mod_cast hsmall
    have h₂ : 2*((N*(2*k) : ℕ) : ℝ) < (E.card : ℝ) := by exact_mod_cast hbig
    have h₃ : ((vertices ps).card : ℝ) ≤ 2*(b.edges.card : ℝ) := by exact_mod_cast hratio
    linarith only [hc, h₁, h₂, mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 2*K)]
  have hne : ps ≠ [] := by
    intro hz; simp only [hz, List.length_nil, Nat.zero_mul] at ce
    rw [ce, Nat.cast_zero, mul_zero, Nat.cast_nonpos] at hgain; omega
  have ends (p) (hp : p ∈ ps) := And.intro (hps.seg p hp).start (hps.seg p hp).finish
  refine ⟨b, ⟨hne, ?_, hps.sep, ?_⟩, ?_, ce, cv ▸ (Finset.card_le_card hv).trans hN,
    load_one (fun p hp he => by have := (hps.seg p hp).length_eq; simp [he] at this) hps.sep,
    fun _ hx => load_zero ends hx, hgain⟩
  · intro p hp; have h := hps.seg p hp
    exact ⟨h.nodup, by rw [h.length_eq]; omega, hX h.start, hX h.finish⟩
  · intro p hp x hxp hxU hci
    rcases Finset.mem_union.mp ((hps.seg p hp).vertices (List.mem_toFinset.mpr hxp)) with hx | hz
    · exact (hcol _ hx hci).elim
    · exact (Finset.disjoint_left.mp hUZ hxU hz).elim
  · intro e he; obtain ⟨p,hp,hep⟩ := Finset.mem_biUnion.mp he
    exact (hps.seg p (List.mem_toFinset.mp hp)).edges hep

end EG.Long
