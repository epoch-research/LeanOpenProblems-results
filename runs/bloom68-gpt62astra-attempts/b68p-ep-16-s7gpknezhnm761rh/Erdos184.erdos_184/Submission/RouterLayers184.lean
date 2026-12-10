import Submission.Clusters184

/-! # Strong predecessor lists in an expanding cluster

Layer zero is the **closed neighborhood** of the root, not just the root. No
large-predecessor condition is needed in this layer: there is a final edge to
the root. At subsequent layers we use a fixed integral threshold `t^990`.
All cuts and neighborhoods refer to the original edge set.
-/

namespace EG184.Router

set_option exponentiation.threshold 2048

universe u
variable {V : Type u}

/-- Edge expansion, in the convention of `EG184.cut_splitting`. -/
def Expands (E : Finset (Sym2 V)) (C : Finset V) (h : ℕ) : Prop := by
  classical exact ∀ X ⊆ C, h * min X.card (C \ X).card ≤ cutSize E X (C \ X)

/-- Read or supply a literal cut hypothesis using the caller's `DecidableEq`.
With the splitter's classical instance the two sides are definitionally equal. -/
theorem expands_iff [d : DecidableEq V] (E : Finset (Sym2 V)) (C : Finset V) (h : ℕ) :
    Expands E C h ↔ ∀ X ⊆ C, h * min X.card (C \ X).card ≤ cutSize E X (C \ X) := by
  cases Subsingleton.elim d (Classical.typeDecidableEq V)
  rfl

/-- Strong lists for all ordered root/vertex pairs of one cluster. The rank is
zero in the initial layer. `height` includes a step for the final edge. -/
structure Layers (E : Finset (Sym2 V)) (C : Finset V) (t : ℕ) where
  rank : V → V → ℕ
  pred : V → V → Finset V
  root_zero : ∀ r ∈ C, rank r r = 0
  height : ∀ r ∈ C, ∀ x ∈ C, rank r x + 1 ≤ t^10
  base : ∀ r ∈ C, ∀ x ∈ C, rank r x = 0 → x = r ∨ s(x,r) ∈ E
  many : ∀ r ∈ C, ∀ x ∈ C, 0 < rank r x → t^990 ≤ (pred r x).card
  down : ∀ r ∈ C, ∀ x ∈ C, ∀ y ∈ pred r x, y ∈ C ∧ s(x,y) ∈ E ∧ rank r y < rank r x

/-- Finite index set of all the non-base predecessor lists. -/
noncomputable def Layers.tests {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ}
    (L : Layers E C t) : Finset (V × V) := by
  classical exact (C.product C).filter fun p => 0 < L.rank p.1 p.2

@[simp] theorem Layers.mem_tests {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ}
    (L : Layers E C t) {r x : V} : (r,x) ∈ L.tests ↔ r ∈ C ∧ x ∈ C ∧ 0 < L.rank r x := by
  classical simp [tests, and_assoc]

/-- The tests supplied to a palette labeling need no more than one list per
ordered pair; each listed set is large *before* labels are chosen. -/
theorem Layers.test_bounds {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ} (L : Layers E C t) :
    L.tests.card ≤ C.card * C.card ∧ ∀ p ∈ L.tests, t^990 ≤ (L.pred p.1 p.2).card := by
  classical
  refine ⟨(Finset.card_filter_le ..).trans_eq (Finset.card_product C C), ?_⟩
  rintro ⟨r,x⟩ hp
  obtain ⟨hr,hx,h⟩ := L.mem_tests.mp hp
  exact L.many r hr x hx h

/-- Absorb a fixed coefficient with one extra power of the integral scale. -/
theorem scale_le {c t i j : ℕ} (ht : 1 ≤ t) (hc : c ≤ t) (hij : i+1 ≤ j) : c*t^i ≤ t^j :=
  calc _ ≤ t*t^i := Nat.mul_le_mul_right _ hc
       _ = t^(i+1) := (pow_succ' ..).symm
       _ ≤ _ := Nat.pow_le_pow_right ht hij

theorem scale_lt {c t i j : ℕ} (hc : c < t) (hij : i+1 ≤ j) : c*t^i < t^j :=
  calc _ < t*t^i := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _)
       _ = t^(i+1) := (pow_succ' ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (by omega) hij

private noncomputable def extra (E : Finset (Sym2 V)) (C T : Finset V) (t : ℕ) : Finset V := by
  classical exact (C \ T).filter fun z => t^990 ≤ (nb E T z).card

private noncomputable def ball (E : Finset (Sym2 V)) (C : Finset V) (r : V) (t : ℕ) : ℕ → Finset V
  | 0 => by classical exact insert r (nb E C r)
  | k+1 => by classical exact ball E C r t k ∪ extra E C (ball E C r t k) t

private theorem ball_sub {E : Finset (Sym2 V)} {C : Finset V} {r : V} {t : ℕ} (hr : r ∈ C)
    (k : ℕ) : ball E C r t k ⊆ C := by
  classical
  induction k with
  | zero => exact Finset.insert_subset hr (Finset.filter_subset ..)
  | succ k ih => exact Finset.union_subset ih ((Finset.filter_subset ..).trans Finset.sdiff_subset)

private theorem ball_mono {E : Finset (Sym2 V)} {C : Finset V} {r : V} {t i j : ℕ} (h : i ≤ j) :
    ball E C r t i ⊆ ball E C r t j := by
  classical exact monotone_nat_of_le_succ (f := ball E C r t) (fun _ => Finset.subset_union_left) h

private theorem degree_lower {E : Finset (Sym2 V)} {C : Finset V} {h : ℕ}
    (hex : Expands E C h) (hc : 1 < C.card) {z : V} (hz : z ∈ C) : h ≤ (nb E C z).card := by
  classical
  have hsub : {z} ⊆ C := Finset.singleton_subset_iff.mpr hz
  have hn := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_singleton] at hn
  have hh := hex {z} hsub
  rw [Finset.card_singleton, min_eq_left (show 1 ≤ (C \ {z}).card by omega), Nat.mul_one,
    cutSize_eq_sum, Finset.sum_singleton] at hh
  exact hh.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))

/-- If the next layer is still incomplete, a missed vertex has degree at least
`t^998` but fewer than `t^990` earlier neighbors. Both sides of the current
cut therefore have size at least `t^997`. Too few newly qualified vertices
would bound its size by `4*t^1992`, contradicting expansion. -/
private theorem growth {E : Finset (Sym2 V)} {C : Finset V} {r : V} {t : ℕ}
    (ht : 8 ≤ t) (hN : C.card ≤ 2*t^1000) (hex : Expands E C (t^998))
    (hr : r ∈ C) (k : ℕ) (hn : ball E C r t (k+1) ≠ C) :
    (ball E C r t k).card + t^992 ≤ (ball E C r t (k+1)).card := by
  classical
  let T := ball E C r t k
  let D := C \ T
  let A := extra E C T t
  have hD : D ⊆ C := Finset.sdiff_subset
  have hA : A ⊆ D := Finset.filter_subset ..
  have hT : T ⊆ C := ball_sub hr k
  have hNext : T ∪ A ⊆ C := Finset.union_subset hT (hA.trans hD)
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp (show ¬ C ⊆ T ∪ A from fun h => hn (Finset.Subset.antisymm hNext h))
  have hzT : z ∉ T := fun h => hz' (Finset.mem_union_left _ h)
  have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨hz, hzT⟩
  have h0 : ball E C r t 0 ⊆ T := ball_mono (Nat.zero_le k)
  have hrT : r ∈ T := h0 (Finset.mem_insert_self ..)
  have hc : 1 < C.card := Finset.one_lt_card.mpr ⟨r, hr, z, hz, fun he => hzT (he ▸ hrT)⟩
  have h1 : 1 ≤ t := by omega
  have hlarge : t^997 ≤ T.card := calc
    _ ≤ t^998 := Nat.pow_le_pow_right h1 (by decide)
    _ ≤ (nb E C r).card := degree_lower hex hc hr
    _ ≤ _ := Finset.card_le_card ((Finset.subset_insert ..).trans h0)
  have hsmall : (nb E T z).card < t^990 := by
    by_contra! hnz
    exact hz' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzD, hnz⟩))
  have hcomp : t^997 ≤ D.card := by
    have sub : nb E C z ⊆ nb E T z ∪ D := by
      intro u hu
      obtain ⟨huC,he⟩ := Finset.mem_filter.mp hu
      by_cases h : u ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huC,h⟩)
    have := (degree_lower hex hc hz).trans ((Finset.card_le_card sub).trans (Finset.card_union_le ..))
    have := scale_le (t := t) h1 (by omega : 2 ≤ t) (by decide : 997+1 ≤ 998)
    have := Nat.pow_le_pow_right (n := t) h1 (by decide : 990 ≤ 997)
    omega
  have dis : Disjoint T A := Finset.disjoint_sdiff.mono_right hA
  change T.card + t^992 ≤ (T ∪ A).card
  rw [Finset.card_union_of_disjoint dis]
  apply Nat.add_le_add_left
  by_contra! small
  have hd : ∀ u ∈ D \ A, (nb E T u).card ≤ t^990 := by
    intro u hu
    obtain ⟨huD,hua⟩ := Finset.mem_sdiff.mp hu
    exact le_of_not_ge (fun h => hua (Finset.mem_filter.mpr ⟨huD,h⟩))
  have est₁ : (∑ u ∈ D \ A, (nb E T u).card) ≤ C.card * t^990 := calc
    _ ≤ ∑ _u ∈ D \ A, t^990 := Finset.sum_le_sum hd
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (t^990) (Finset.card_le_card (Finset.sdiff_subset.trans hD : D \ A ⊆ C))
  have est₂ : (∑ u ∈ A, (nb E T u).card) ≤ t^992 * C.card := calc
    _ ≤ ∑ _u ∈ A, C.card := Finset.sum_le_sum fun _ _ => Finset.card_le_card ((Finset.filter_subset ..).trans hT)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right C.card small.le
  have lo : t^998 * t^997 ≤ cutSize E D T := calc
    _ ≤ t^998 * min T.card D.card := Nat.mul_le_mul_left _ (le_min hlarge hcomp)
    _ ≤ _ := (hex T hT).trans_eq (cutSize_comm E T D)
  rw [cutSize_eq_sum, ← Finset.sum_sdiff hA] at lo
  have hi : C.card*t^990 + t^992*C.card ≤ 4*t^1992 := calc
    _ ≤ (2*t^1000)*t^992 + t^992*(2*t^1000) := Nat.add_le_add
      (Nat.mul_le_mul hN (Nat.pow_le_pow_right h1 (by decide))) (Nat.mul_le_mul_left _ hN)
    _ = 4*(t^1000 * t^992) := by ring
    _ = _ := by rw [← pow_add]
  have bad := lo.trans ((Nat.add_le_add est₁ est₂).trans hi)
  rw [← pow_add] at bad
  exact (scale_lt (by omega : 4 < t) (by decide : 1992+1 ≤ 998+997)).not_ge bad

private theorem cover {E : Finset (Sym2 V)} {C : Finset V} {r : V} {t : ℕ}
    (ht : 8 ≤ t) (hN : C.card ≤ 2*t^1000) (hex : Expands E C (t^998)) (hr : r ∈ C) :
    ball E C r t (t^9) = C := by
  have grow (k : ℕ) (hn : ball E C r t k ≠ C) : k*t^992 ≤ (ball E C r t k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hn' : ball E C r t k ≠ C := fun h => hn (Finset.Subset.antisymm (ball_sub hr _)
        ((show C ⊆ ball E C r t k from h.ge).trans (ball_mono (Nat.le_succ k))))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih hn') _).trans (growth ht hN hex hr k hn)
  by_contra hn
  have big := (grow _ hn).trans ((Finset.card_le_card (ball_sub hr _)).trans hN)
  rw [← pow_add] at big
  exact (scale_lt (by omega : 2 < t) (by decide : 1000+1 ≤ 9+992)).not_ge big

/-- Construct strong predecessor sets from the splitter's expansion inequality.
The absolute integral threshold `8` suffices, also for empty and singleton
clusters. No looplessness or ambient finiteness assumption is needed. -/
noncomputable def buildLayers {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ}
    (ht : 8 ≤ t) (hN : C.card ≤ 2*t^1000) (hex : Expands E C (t^998)) : Layers E C t := by
  classical
  let existsLayer (r x : V) := ∃ k, x ∈ ball E C r t k
  let rank (r x : V) := if h : existsLayer r x then Nat.find h else 0
  have reach {r x : V} (hr : r ∈ C) (hx : x ∈ C) : existsLayer r x :=
    ⟨t^9, (cover ht hN hex hr).symm ▸ hx⟩
  have atRank {r x : V} (hr : r ∈ C) (hx : x ∈ C) : x ∈ ball E C r t (rank r x) := by
    simpa only [rank, dif_pos (reach hr hx)] using Nat.find_spec (reach hr hx)
  have first {r x : V} {k : ℕ} (hx : x ∈ ball E C r t k) : rank r x ≤ k := by
    have he : existsLayer r x := ⟨k,hx⟩
    simpa only [rank, dif_pos he] using Nat.find_min' he hx
  let pred (r x : V) := if rank r x = 0 then ∅ else nb E (ball E C r t (rank r x - 1)) x
  refine ⟨rank, pred, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r _ => Nat.eq_zero_of_le_zero (first (k := 0) (Finset.mem_insert_self r _))
  · intro r hr x hx
    have h := first (k := t^9) (r := r) (x := x) ((cover ht hN hex hr).symm ▸ hx)
    have hp : 0 < t^9 := pow_pos (by omega) _
    have hscale := scale_le (by omega : 1 ≤ t) (by omega : 2 ≤ t) (by decide : 9+1 ≤ 10)
    omega
  · intro r hr x hx h0
    have h := atRank hr hx
    rw [h0] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Sym2.eq_swap ▸ (Finset.mem_filter.mp h).2)
  · intro r hr x hx hpos
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have h := atRank hr hx
    rw [hk] at h
    have hnot : x ∉ ball E C r t k := fun hx' => by have := first hx'; omega
    have hnew := (Finset.mem_union.mp h).resolve_left hnot
    simpa only [pred, if_neg hpos.ne', hk, Nat.succ_sub_one] using (Finset.mem_filter.mp hnew).2
  · intro r hr x _ y hy
    by_cases h0 : rank r x = 0
    · simp [pred,h0] at hy
    · simp only [pred, if_neg h0, nb, Finset.mem_filter] at hy
      exact ⟨ball_sub hr _ hy.1, hy.2, (first hy.1).trans_lt (by omega)⟩

/-- Read a mathlib walk back into the vertex-list representation of `Basic184`. -/
theorem lineEdges_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    lineEdges p.support = p.edges := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, ← ih, ← p.cons_tail_support]
    rfl

/-- Descent with restricted choices. The graph `G` can encode the edges still
available at request time. Every step except a final base edge actually uses
a listed predecessor. -/
theorem Layers.descend {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ} (L : Layers E C t)
    (G : SimpleGraph V) {r : V} (hr : r ∈ C) (A : Finset V) (sub : A ⊆ C)
    (base : ∀ z ∈ A, z ≠ r → L.rank r z = 0 → G.Adj z r)
    (step : ∀ z ∈ A, 0 < L.rank r z → ∃ y ∈ L.pred r z, y ∈ A ∧ G.Adj z y)
    (z : V) (hz : z ∈ A) : ∃ p : G.Walk z r, p.IsPath ∧ p.length ≤ L.rank r z + 1 ∧
      p.support.IsChain (fun a b => b ∈ L.pred r a ∨ L.rank r a = 0 ∧ b = r) ∧
      ∀ v ∈ p.support, v = r ∨ v ∈ A ∧ L.rank r v ≤ L.rank r z := by
  by_cases hzr : z = r
  · subst z
    exact ⟨.nil, .nil, by simp, by simp, by simp⟩
  by_cases hzero : L.rank r z = 0
  · let h := base z hz hzr hzero
    refine ⟨h.toWalk, h.isPath_toWalk, by simp, ?_, ?_⟩
    · simp [hzero]
    · simp [hz]
  · obtain ⟨y,hp,hy,hzy⟩ := step z hz (Nat.pos_of_ne_zero hzero)
    have hdown := (L.down r hr z (sub hz) y hp).2.2
    obtain ⟨p,hs,hl,hc,hv⟩ := L.descend G hr A sub base step y hy
    refine ⟨p.cons hzy, hs.cons (fun hmem => ?_), ?_, ?_, ?_⟩
    · rcases hv z hmem with he | ⟨_,hle⟩
      · exact hzr he
      · omega
    · simp only [SimpleGraph.Walk.length_cons]; omega
    · rw [SimpleGraph.Walk.support_cons, ← p.cons_tail_support] at *
      exact .cons_cons (Or.inl hp) hc
    · intro v hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr ⟨hz,le_rfl⟩
      · exact (hv v hmem).imp_right fun h => ⟨h.1,h.2.trans hdown.le⟩
termination_by L.rank r z

/-- In particular every cluster vertex has a simple descending vertex list to
the root of at most `t^10` edges. -/
theorem Layers.descending_path {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ} (L : Layers E C t)
    (ht : 0 < t) {r z : V} (hr : r ∈ C) (hz : z ∈ C) : ∃ p : List V,
      p.head? = some z ∧ p.getLast? = some r ∧ p.Nodup ∧ (lineEdges p).length ≤ t^10 ∧
      edgeListSet p ⊆ E ∧ (∀ v ∈ p, v ∈ C) ∧
      p.IsChain (fun a b => b ∈ L.pred r a ∨ L.rank r a = 0 ∧ b = r) := by
  classical
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have base : ∀ x ∈ C, x ≠ r → L.rank r x = 0 → G.Adj x r :=
    fun x hx hne hzero => ⟨(L.base r hr x hx hzero).resolve_left hne, hne⟩
  have step : ∀ x ∈ C, 0 < L.rank r x → ∃ y ∈ L.pred r x, y ∈ C ∧ G.Adj x y := by
    intro x hx hpos
    obtain ⟨y,hy⟩ := Finset.card_pos.mp ((pow_pos ht 990).trans_le (L.many r hr x hx hpos))
    obtain ⟨hyC,he,hlt⟩ := L.down r hr x hx y hy
    exact ⟨y,hy,hyC,he,fun h => (h ▸ hlt).false⟩
  obtain ⟨p,hs,hl,hc,hv⟩ := L.descend G hr C (fun _ h => h) base step z hz
  refine ⟨p.support, ?_, ?_, hs.support_nodup, ?_, ?_, ?_, hc⟩
  · simp [List.head?_eq_some_head p.support_ne_nil]
  · simp [List.getLast?_eq_some_getLast p.support_ne_nil]
  · simpa [lineEdges_support] using hl.trans (L.height r hr z hz)
  · rintro e he
    obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
    exact (p.adj_of_mem_edges (by simpa [edgeListSet, lineEdges_support] using he)).1
  · intro v h
    exact (hv v h).elim (fun he => he ▸ hr) And.left

end EG184.Router
