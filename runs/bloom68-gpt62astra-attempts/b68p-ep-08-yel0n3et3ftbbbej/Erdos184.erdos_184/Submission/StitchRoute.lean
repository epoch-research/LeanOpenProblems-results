import Submission.StitchThread

/-! Route successive batches. The spent graph `P` includes the base edges. At
an endpoint charge its whole new degree (at most four) to a fresh base edge;
all other new vertices were light in `P`. This handles middle/endpoint role
changes without needing a fixed set of dedicated middle vertices. -/
namespace EG.Stitching
open Finset
variable {V : Type*} [DecidableEq V]

abbrev deg (G : ES V) (x : V) := (Bulk.inc G x).card

private theorem deg_mono {G H : ES V} (h : G ⊆ H) (x : V) : deg G x ≤ deg H x :=
  card_le_card (filter_subset_filter _ h)

private theorem deg_add {G H : ES V} (x : V) : deg (G ∪ H) x ≤ deg G x + deg H x := by
  simp only [deg,Bulk.inc,filter_union]; exact card_union_le ..

private theorem deg_add_eq {G H : ES V} (h : Disjoint G H) (x : V) : deg (G ∪ H) x = deg G x + deg H x := by
  simp only [deg,Bulk.inc,filter_union]; exact card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))

private theorem verts_mono {G H : ES V} (h : G ⊆ H) : Bulk.verts G ⊆ Bulk.verts H := biUnion_subset_biUnion_of_subset_left _ h

theorem bases_mono {A B : Finset (Seg V)} (h : A ⊆ B) : bases A ⊆ bases B := biUnion_subset_biUnion_of_subset_left _ h

theorem bases_separate {S A B : Finset (Seg V)} (hd : (S : Set (Seg V)).PairwiseDisjoint Seg.base)
    (ha : A ⊆ S) (hb : B ⊆ S) (h : Disjoint A B) : Disjoint (bases A) (bases B) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨p,hp,hep⟩ := mem_biUnion.mp he
  obtain ⟨q,hq,heq⟩ := mem_biUnion.mp he'
  exact disjoint_left.mp (hd (ha hp) (hb hq) (fun eq => disjoint_left.mp h hp (eq ▸ hq))) hep heq

private lemma verts_bases (A : Finset (Seg V)) : Bulk.verts (bases A) = A.biUnion Seg.verts := by
  calc
    _ = A.biUnion (fun p => Bulk.verts p.base) := biUnion_biUnion ..
    _ = _ := biUnion_congr rfl (fun p _ => p.verts_base)

private lemma on_union {W : Finset V} {F R : ES V} (h : On W F) (h' : On W R) : On W (F ∪ R) :=
  fun e he => (mem_union.mp he).elim (h e) (h' e)

structure BatchOK (T : Finset V) (col : V → ℕ) (M : ℕ) (A : Finset (Seg V)) : Prop where
  size : A.card ≤ M
  sep : (A : Set (Seg V)).PairwiseDisjoint Seg.verts
  edges : (A : Set (Seg V)).PairwiseDisjoint Seg.base
  good : ∀ p ∈ A, p.Good T
  uniform : ∃ ij, ∀ p ∈ A, p.typ col = ij

private theorem even_part [Fintype V] {W T U : Finset V} {E : ES V} {light : V → Prop} {M : ℕ} {c : V → ℕ}
    {A : Finset (Seg V)} (heven : 2 ∣ A.card) (hs : A.card ≤ M) (hsep : (A : Set (Seg V)).PairwiseDisjoint Seg.verts)
    (hV : ∀ p ∈ A, p.Good T ∧ p.verts ⊆ U) (ht : ∃ ij, ∀ p ∈ A, p.typ c = ij)
    (hj : Join T U c E light M) (hon : On W (bases A ∪ E)) :
    ∃ Q, Pack Q 1 ∧ bases A ⊆ Q ∧ Q ⊆ bases A ∪ E ∧ Q.card ≤ 4*A.card ∧
      (∀ x, deg Q x ≤ 2) ∧ ∀ x ∈ Bulk.verts Q, x ∈ Bulk.verts (bases A) ∨ light x := by
  by_cases h : A.Nonempty
  · obtain ⟨ij,hij⟩ := ht
    obtain ⟨Q,hcy,hlo,hhi,hcard,hvs⟩ := even_cycle hj A h heven hs hsep hV Subset.rfl ij hij
    exact ⟨Q,pack_one (Or.inl hcy),hlo,hhi,hcard,Bulk.inc_cycle_le_two (hon.subset hhi) hcy,
      by simpa only [verts_bases] using hvs⟩
  · have eq := not_nonempty_iff_eq_empty.mp h
    subst A
    exact ⟨∅,pack_empty.mono (by decide),by simp,empty_subset _,by simp,by simp [deg,Bulk.inc],by simp [Bulk.verts]⟩

/-- Set aside at most one segment as at most two singleton pieces. -/
private theorem one_batch [Fintype V] {W T : Finset V} {col : V → ℕ} {M : ℕ} {A : Finset (Seg V)}
    (h : BatchOK T col M A) {E : ES V} {light : V → Prop} (hon : On W (bases A)) (hon' : On W E)
    (hdis : Disjoint (bases A) E) (hj : Join T (A.biUnion Seg.verts) col E light M) :
    ∃ Q, Pack Q 3 ∧ bases A ⊆ Q ∧ Q ⊆ bases A ∪ E ∧ Q.card ≤ 4*(bases A).card ∧
      (∀ x, deg Q x ≤ 4) ∧ ∀ x ∈ Bulk.verts Q, x ∈ Bulk.verts (bases A) ∨ light x := by
  classical
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (Nat.div_mul_le_self A.card 2)
  let K := A \ L
  have hK : K ⊆ A := sdiff_subset
  have hk : K.card + L.card = A.card := card_sdiff_add_card_eq_card hL
  have h1 : K.card ≤ 1 := by omega
  have hcost : (bases K).card ≤ 2*K.card := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p ∈ K, 2 := sum_le_sum fun p _ => p.base_card
    _ = _ := by simp [Nat.mul_comm]
  have hLU : Disjoint (bases L) (bases K) := bases_separate h.edges hL hK (disjoint_sdiff_self_right)
  have he : 2 ∣ L.card := by rw [hl]; exact dvd_mul_left ..
  obtain ⟨Q,hpk,hlo,hhi,hcard,hd,hvs⟩ := even_part he ((card_le_card hL).trans h.size) (h.sep.subset hL)
    (fun p hp => ⟨h.good _ (hL hp),subset_biUnion_of_mem _ (hL hp)⟩)
    (h.uniform.imp (fun ij hc p hp => hc p (hL hp))) hj (on_union (hon.subset (bases_mono hL)) hon')
  have hpK := pack_singles (hon.subset (bases_mono hK))
  have hdK : Disjoint Q (bases K) := (disjoint_union_left.mpr ⟨hLU,hdis.symm.mono_right (bases_mono hK)⟩).mono_left hhi
  have eq : bases L ∪ bases K = bases A := by
    rw [←union_biUnion,union_comm,sdiff_union_of_subset hL]
  refine ⟨Q ∪ bases K,(hpk.union hpK hdK).mono (by omega),?_,?_,?_,?_,?_⟩
  · rw [←eq]; exact union_subset_union_left hlo
  · exact union_subset (hhi.trans (union_subset_union_left (bases_mono hL)))
      ((bases_mono hK).trans subset_union_left)
  · have := card_union_le Q (bases K); have := card_le_bases h.edges; omega
  · intro x
    have hq := deg_add (G := Q) (H := bases K) x
    have := hd x; have := card_filter_le (bases K) (fun e : Sym2 V => x ∈ e)
    change deg (bases K) x ≤ _ at this
    omega
  · intro x hx
    rw [Bulk.verts,union_biUnion] at hx
    rcases mem_union.mp hx with hx | hx
    · exact (hvs x hx).imp (fun hs => verts_mono (bases_mono hL) hs) id
    · exact Or.inl (verts_mono (bases_mono hK) hx)

/-- For a spent graph of bounded size and endpoint degree, all exclusions together
are smaller than the reservoir codegree. -/
private lemma fresh {W T : Finset V} {F R P : ES V} {c : V → ℕ} {D M B : ℕ}
    (hB : 0 < B) (hon : On W P) (htot : P.card ≤ 4*F.card)
    (hd : ∀ x ∈ T, deg P x ≤ B+4+4*D)
    (hcode : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x = c y →
      8*F.card/B + 7*M + 2*(B+4+4*D) < (nb W R x ∩ nb W R y).card)
    (U : Finset V) (hU : U.card ≤ 3*M) : Join T U c (R \ P) (fun v => deg P v ≤ B) M := by
  classical
  let heavy := W.filter fun v => B < (nb W P v).card
  have hb : heavy.card ≤ 8*F.card/B := (Nat.le_div_iff_mul_le hB).mpr
    ((Bulk.heavy_bound hon B).trans (by omega))
  intro Z hZ x hx y hy hxy hcol
  let nx := nb W P x
  let ny := nb W P y
  have hnx : nx.card ≤ B+4+4*D := (Bulk.inc_card hon x) ▸ hd x hx
  have hny : ny.card ≤ B+4+4*D := (Bulk.inc_card hon y) ▸ hd y hy
  let bad := heavy ∪ U ∪ Z ∪ nx ∪ ny
  have hbad : bad.card < (nb W R x ∩ nb W R y).card := by
    have := card_union_le heavy U; have := card_union_le (heavy ∪ U) Z
    have := card_union_le (heavy ∪ U ∪ Z) nx; have := card_union_le (heavy ∪ U ∪ Z ∪ nx) ny
    have := hcode x hx y hy hxy hcol; dsimp only [bad]; omega
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨hmx,hmy⟩ := mem_inter.mp hm
  obtain ⟨hmW,hxe⟩ := mem_nb.mp hmx
  simp only [bad,mem_union,not_or] at hn
  refine ⟨m,hn.1.1.2,hn.1.1.1.2,?_,mem_sdiff.mpr ⟨hxe,?_⟩,mem_sdiff.mpr ⟨(mem_nb.mp hmy).2,?_⟩⟩
  · change deg P m ≤ B
    rw [deg,Bulk.inc_card hon]
    exact le_of_not_gt (fun h => hn.1.1.1.1 (mem_filter.mpr ⟨hmW,h⟩))
  · exact fun he => hn.1.2 (mem_nb.mpr ⟨hmW,he⟩)
  · exact fun he => hn.2 (mem_nb.mpr ⟨hmW,he⟩)

/-- The resource invariant uses `deg P x ≤ B+4+4*deg G x`, where `G` is
the union of bases already processed. Disjoint bases make the credits additive. -/
theorem route_batches [Fintype V] {ι : Type*} {W T : Finset V} {F R : ES V} {c : V → ℕ} {D M B : ℕ}
    (hF : On W F) (hR : On W R) (dis : Disjoint F R) (hB : 0 < B)
    (hdeg : ∀ x ∈ T, (nb W F x).card ≤ D)
    (hcode : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x = c y →
      8*F.card/B + 7*M + 2*(B+4+4*D) < (nb W R x ∩ nb W R y).card)
    (I : Finset ι) (bch : ι → Finset (Seg V))
    (hI : ∀ i ∈ I, BatchOK T c M (bch i))
    (hdis : (I : Set ι).PairwiseDisjoint fun i => bases (bch i))
    (hsub : I.biUnion (fun i => bases (bch i)) ⊆ F) :
    let G := I.biUnion (fun i => bases (bch i))
    ∃ P, Pack P (3*I.card) ∧ G ⊆ P ∧ P ⊆ G ∪ R ∧ P.card ≤ 4*G.card ∧
      ∀ x ∈ T, deg P x ≤ B+4+4*deg G x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simpa using (pack_empty (V := V)),by simp,by simp,by simp,by simp [deg,Bulk.inc]⟩
  | @insert i I hi ih =>
    let G := I.biUnion (fun j => bases (bch j))
    let A := bch i
    let H := bases A
    have heq : (insert i I).biUnion (fun j => bases (bch j)) = H ∪ G := biUnion_insert ..
    have hon := hI i (mem_insert_self ..)
    rw [heq] at hsub
    obtain ⟨hHF,hGF⟩ := union_subset_iff.mp hsub
    rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem hi] at hdis
    have sep : Disjoint H G := (disjoint_biUnion_right ..).mpr hdis.2
    obtain ⟨P,hpack,hlo,hhi,hcard,hbudget⟩ := ih (fun j hj => hI j (mem_insert_of_mem hj)) hdis.1 hGF
    have hOnP := (on_union (hF.subset hGF) hR).subset hhi
    have hEnd (x) (hx : x ∈ T) : deg P x ≤ B+4+4*D := by
      have h := (deg_mono hGF x).trans ((Bulk.inc_card hF x).le.trans (hdeg x hx))
      have := hbudget x hx; change deg P x ≤ B+4+4*deg G x at this; omega
    have hcount : (A.biUnion Seg.verts).card ≤ 3*M := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _p ∈ A, 3 := sum_le_sum fun p _ => p.verts_card
      _ = 3*A.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 3 hon.size
    have hj := fresh hB hOnP (hcard.trans (Nat.mul_le_mul_left _ (card_le_card hGF))) hEnd hcode _ hcount
    obtain ⟨Q,hpk,hH,hQ,hsize,hdegree,hvs⟩ := one_batch hon (hF.subset hHF) (hR.subset sdiff_subset)
      (dis.mono hHF sdiff_subset) hj
    have hHP : Disjoint H P := (disjoint_union_right.mpr ⟨sep,dis.mono_left hHF⟩).mono_right hhi
    have hQP : Disjoint Q P := (disjoint_union_left.mpr ⟨hHP,sdiff_disjoint⟩).mono_left hQ
    dsimp only; rw [heq,card_insert_of_notMem hi,card_union_of_disjoint sep]
    refine ⟨Q ∪ P,(hpk.union hpack hQP).mono (by omega),union_subset_union hH hlo,?_,?_,?_⟩
    · have subQ : Q ⊆ (H ∪ G) ∪ R := hQ.trans (union_subset_union subset_union_left sdiff_subset)
      exact union_subset subQ (hhi.trans (union_subset_union_left subset_union_right))
    · have := card_union_le Q P; change Q.card ≤ 4*H.card at hsize; change P.card ≤ 4*G.card at hcard; omega
    · intro x hx
      rw [deg_add_eq sep]
      have le := deg_add (G := Q) (H := P) x
      have bound := hbudget x hx; change deg P x ≤ B+4+4*deg G x at bound
      have dq := hdegree x
      by_cases hmem : x ∈ Bulk.verts Q
      · rcases hvs x hmem with hbase | hlight
        · have pos : 0 < deg H x := card_pos.mpr (Bulk.mem_verts.mp hbase); omega
        · omega
      · have z : deg Q x = 0 := Nat.eq_zero_of_not_pos fun pos => hmem (Bulk.mem_verts.mpr (card_pos.mp pos))
        omega

end EG.Stitching
