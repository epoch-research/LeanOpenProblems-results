import FormalConjecturesUtil

/-! A same-order degree cap by a maximal bounded-degree subgraph. -/
namespace Erdos713.DegreeCap
open Finset SimpleGraph
variable {V : Type*} [Fintype V]

open scoped Classical in
private lemma degree_add_edge_le (G : SimpleGraph V) {a b : V} (B : ℕ)
    (ha : G.degree a < B) (hb : G.degree b < B) (hall : ∀ x, G.degree x ≤ B) :
    ∀ x, (G ⊔ edge a b).degree x ≤ B := by
  classical
  intro x
  change ((G ⊔ edge a b).neighborFinset x).card ≤ B
  by_cases hx : x = a
  · subst x
    apply le_trans (card_le_card (t := insert b (G.neighborFinset a)) ?_) ((card_insert_le ..).trans ha)
    intro y h
    rcases ((mem_neighborFinset _ _ _).mp h) with hadj|hadj
    · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hadj)
    · rcases (edge_adj ..).mp hadj with ⟨(⟨_,rfl⟩|⟨rfl,rfl⟩), hne⟩
      · exact mem_insert_self ..
      · exact (hne rfl).elim
  by_cases hy : x = b
  · subst x
    apply le_trans (card_le_card (t := insert a (G.neighborFinset b)) ?_) ((card_insert_le ..).trans hb)
    intro y h
    rcases ((mem_neighborFinset _ _ _).mp h) with hadj|hadj
    · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hadj)
    · rcases (edge_adj ..).mp hadj with ⟨(⟨hx',_⟩|⟨_,rfl⟩), _⟩
      · exact (hx hx').elim
      · exact mem_insert_self ..
  apply (card_le_card (t := G.neighborFinset x) ?_).trans (hall x)
  intro y h
  rcases ((mem_neighborFinset _ _ _).mp h) with hadj|hadj
  · exact (mem_neighborFinset _ _ _).mpr hadj
  · rcases ((edge_adj ..).mp hadj).1 with ⟨h,_⟩|⟨h,_⟩
    · exact (hx h).elim
    · exact (hy h).elim

open scoped Classical in
lemma saturated_cap (G : SimpleGraph V) (B : ℕ) : ∃ J ≤ G, ∃ S : Finset V,
    (∀ x, J.degree x ≤ B) ∧ S.card * B ≤ 2 * J.edgeFinset.card ∧
    G.edgeFinset.card ≤ J.edgeFinset.card + ∑ x ∈ S, G.degree x := by
  classical
  let P (J : SimpleGraph V) := J ≤ G ∧ ∀ x, J.degree x ≤ B
  let pool := univ.filter P
  have hn : pool.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot_le, fun x ↦ ?_⟩⟩
    rw [← card_neighborFinset_eq_degree]
    rw [neighborFinset_bot,card_empty]
    exact Nat.zero_le _
  obtain ⟨J,hJ,hmax⟩ := exists_max_image pool (fun J ↦ J.edgeFinset.card) hn
  have ⟨hJG,hJB⟩ := (mem_filter.mp hJ).2
  let S := univ.filter (fun x ↦ J.degree x = B)
  have hs (x : V) : x ∈ S ↔ J.degree x = B := by simp [S]
  have hcover {x y} (hxy : G.Adj x y) (hnxy : ¬J.Adj x y) : x ∈ S ∨ y ∈ S := by
    by_contra! hh
    have hx : J.degree x < B := lt_of_le_of_ne (hJB x) (fun he ↦ hh.1 ((hs _).mpr he))
    have hy : J.degree y < B := lt_of_le_of_ne (hJB y) (fun he ↦ hh.2 ((hs _).mpr he))
    have hp : J ⊔ edge x y ∈ pool := mem_filter.mpr ⟨mem_univ _,
      sup_le hJG ((edge_le_iff G).mpr (Or.inr hxy)), by convert! degree_add_edge_le _ _ hx hy hJB⟩
    have hle : (J ⊔ edge x y).edgeFinset.card ≤ J.edgeFinset.card := by convert! hmax _ hp
    rw [J.card_edgeFinset_sup_edge hnxy hxy.ne] at hle
    omega
  refine ⟨J,hJG,S,hJB,?_,?_⟩
  · calc
      S.card * B = ∑ x ∈ S, J.degree x := by rw [sum_congr rfl fun x hx ↦ (hs x).mp hx, sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ x : V, J.degree x := sum_le_sum_of_subset (subset_univ _)
      _ = _ := J.sum_degrees_eq_twice_card_edges
  · have hsub : G.edgeFinset ⊆ J.edgeFinset ∪ S.biUnion (fun v ↦ G.incidenceFinset v) := by
      intro e he
      induction e using Sym2.inductionOn with | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp he
      by_cases hJxy : J.Adj x y
      · exact mem_union_left _ (mem_edgeFinset.mpr hJxy)
      · apply mem_union_right _
        rcases hcover hxy hJxy with hx|hy
        · exact mem_biUnion.mpr ⟨x,hx,by rw [incidenceFinset_eq_filter]; simp [he]⟩
        · exact mem_biUnion.mpr ⟨y,hy,by rw [incidenceFinset_eq_filter]; simp [he]⟩
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le ..
      _ ≤ _ := Nat.add_le_add_left (by simpa using card_biUnion_le (s:=S) (t:=fun v ↦ G.incidenceFinset v)) _

open scoped Classical in
lemma thin (G : SimpleGraph V) (B : ℕ) : ∃ J ≤ G,
    (∀ x, J.degree x ≤ B) ∧ B * G.edgeFinset.card ≤ (B + 2 * G.maxDegree) * J.edgeFinset.card := by
  classical
  obtain ⟨J,hJG,S,hdeg,ht,hs⟩ := saturated_cap G B
  have hsum : ∑ x ∈ S, G.degree x ≤ S.card * G.maxDegree :=
    (sum_le_sum (fun x _ ↦ G.degree_le_maxDegree x)).trans_eq (by simp)
  refine ⟨J,hJG,hdeg, ?_⟩
  calc
    _ ≤ _ := Nat.mul_le_mul_left B (hs.trans (Nat.add_le_add_left hsum _))
    _ = B*J.edgeFinset.card + (S.card * B) * G.maxDegree := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    _ = _ := by ring

open scoped Classical in
/-- If the extra loss from saturation of all high-degree vertices would violate the target,
there is a subgraph with at least the requested density obeying the desired degree cap. -/
lemma thin_target (G : SimpleGraph V) {B : ℕ} {t ε : ℝ}
    (hB : 0 < B) (ht : 0 ≤ t) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hE : t ≤ G.edgeFinset.card)
    (hD : 2 * (G.maxDegree : ℝ) * t ≤ ε * B * G.edgeFinset.card) :
    ∃ J ≤ G, J.maxDegree ≤ B ∧ (1-ε)*t ≤ J.edgeFinset.card := by
  classical
  obtain ⟨J,hJG,hJB,hh⟩ := thin G B
  refine ⟨J,hJG,J.maxDegree_le_of_forall_degree_le _ hJB, ?_⟩
  have hz : 0 < (B : ℝ) := by exact_mod_cast hB
  have hh' : (B:ℝ) * G.edgeFinset.card ≤ B * (J.edgeFinset.card : ℝ) +
      2*(G.maxDegree:ℝ)* J.edgeFinset.card := by
    exact_mod_cast (hh.trans_eq (by ring))
  by_contra! h
  have ht' : (J.edgeFinset.card : ℝ) ≤ t := h.le.trans (by nlinarith only [mul_nonneg hε ht])
  have hD' := (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*(G.maxDegree:ℝ))).trans hD
  have hJ := mul_lt_mul_of_pos_left h hz
  have hF := mul_le_mul_of_nonneg_left hE (mul_nonneg hz.le (sub_nonneg.mpr hε'))
  linarith only [hh',hD',hJ,hF]

open scoped Classical in
/-- With `e ≥ t n √n` and bounded ratio of maximum to mean degree, we may cap all
vertex degrees at `A√n` while preserving at least `(1−ε)t n √n` edges, even when
`e/n√n` tends to infinity. -/
lemma thin_sqrt (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) {t K ε : ℝ}
    (ht : 0 < t) (hK : 0 < K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hE : t * n * Real.sqrt n ≤ G.edgeFinset.card)
    (hD : (G.maxDegree:ℝ) * n ≤ K * G.edgeFinset.card) :
    ∃ J ≤ G, (J.maxDegree:ℝ) ≤ (2*K*t/ε+1) * Real.sqrt n ∧
      (1-ε)*t*n*Real.sqrt n ≤ J.edgeFinset.card := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  let A := 2*K*t/ε
  let B := ⌈A*Real.sqrt n⌉₊
  have ha : 0 < A := by positivity
  have hctx := Nat.le_ceil (A*Real.sqrt n)
  change A * Real.sqrt n ≤ (B:ℝ) at hctx
  have hb : 0 < (B:ℝ) := (mul_pos ha (Real.sqrt_pos.mpr hn')).trans_le hctx
  have hgoal : 2 * (G.maxDegree:ℝ) * (t*n*Real.sqrt n) ≤ ε*B*G.edgeFinset.card := by
    calc
      _ = ((G.maxDegree:ℝ)*n) * (2*t*Real.sqrt n) := by ring
      _ ≤ (K*G.edgeFinset.card) * (2*t*Real.sqrt n) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = ε * (A*Real.sqrt n) * G.edgeFinset.card := by dsimp [A]; field_simp
      _ ≤ ε*B*G.edgeFinset.card := by gcongr
  obtain ⟨J,hJG,hJB,hJ⟩ := thin_target G (B:=B) (by exact_mod_cast hb) (by positivity) hε.le hε' hE hgoal
  refine ⟨J,hJG,?_,?_⟩
  · have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ A*Real.sqrt n)
    change (B:ℝ) < _ at h
    calc
      (J.maxDegree:ℝ) ≤ (B:ℝ) := by exact_mod_cast hJB
      _ ≤ A*Real.sqrt n + 1 := h.le
      _ ≤ _ := by dsimp [A]; linarith
  · convert hJ using 1; ring

end Erdos713.DegreeCap

#print axioms Erdos713.DegreeCap.thin_sqrt
