import FormalConjecturesUtil

/-! Local counting lemmas for the book of `s` squares with a common edge. -/

namespace E713.Book

open SimpleGraph Finset Function

/-- Two spine vertices and two internal vertices per page. -/
abbrev BookV (s : ℕ) := Bool ⊕ (Fin s × Bool)

def x0 {s : ℕ} : BookV s := .inl false
def x1 {s : ℕ} : BookV s := .inl true
def z {s : ℕ} (i : Fin s) : BookV s := .inr (i, false)
def w {s : ℕ} (i : Fin s) : BookV s := .inr (i, true)

/-- The Boolean coordinate is the bipartition color. Two internal vertices can
be adjacent only on the same page. The page cycle is `x0, x1, z i, w i, x0`. -/
def BookAdj {s : ℕ} : BookV s → BookV s → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr (_, b) => a ≠ b
  | .inr (_, a), .inl b => a ≠ b
  | .inr (i, a), .inr (j, b) => i = j ∧ a ≠ b

/-- The graph consisting of `s` squares sharing exactly the spine edge. -/
def D (s : ℕ) : SimpleGraph (BookV s) where
  Adj := BookAdj
  symm := ⟨by rintro (a | ⟨i,a⟩) (b | ⟨j,b⟩) h <;> simp_all [BookAdj, eq_comm]⟩
  loopless := ⟨by rintro (a | ⟨i,a⟩) <;> simp [BookAdj]⟩

instance (s : ℕ) : DecidableRel (D s).Adj := by
  rintro (a | ⟨i,a⟩) (b | ⟨j,b⟩) <;> dsimp [D, BookAdj] <;> infer_instance

section FiniteDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finite set of common neighbors. -/
def C (x z : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset z

/-- Distinct vertices with at least `L` common neighbors. -/
def Heavy (L : ℕ) (x z : V) : Prop := x ≠ z ∧ L ≤ (C G x z).card

instance (L : ℕ) (x z : V) : Decidable (Heavy G L x z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Heavy centers at the directed spine edge `xy`, on the `y` side. -/
def A (L : ℕ) (x y : V) : Finset V := (G.neighborFinset y).filter (Heavy G L x)

/-- Number of oriented internal pairs `(z,w)` giving a square `x,y,z,w`
whose two opposite pairs both have fewer than `L` common neighbors. -/
def thinSquareCount (L : ℕ) (x y : V) : ℕ :=
  ∑ z ∈ G.neighborFinset y, ∑ w ∈ G.neighborFinset x,
    if x ≠ z ∧ y ≠ w ∧ G.Adj z w ∧ (C G x z).card < L ∧ (C G y w).card < L then 1 else 0

@[simp] theorem mem_C {x z u : V} : u ∈ C G x z ↔ G.Adj x u ∧ G.Adj z u := by
  simp [C]

@[simp] theorem mem_A {L : ℕ} {x y u : V} : u ∈ A G L x y ↔ G.Adj y u ∧ Heavy G L x u := by
  simp [A]

end FiniteDefs

variable {V : Type*} (G : SimpleGraph V)

/-- An oriented page on the fixed directed edge `xy`. -/
structure Page (x y : V) (p : V × V) : Prop where
  yz : G.Adj y p.1
  xw : G.Adj x p.2
  zw : G.Adj p.1 p.2
  xz : x ≠ p.1
  yw : y ≠ p.2

/-- Unordered support of an oriented internal pair. -/
def ends [DecidableEq V] (p : V × V) : Finset V := {p.1, p.2}

private def pick {α : Type*} (p : α × α) : Bool → α
  | false => p.1
  | true => p.2

private theorem pick_mem [DecidableEq V] (p : V × V) (a : Bool) : pick p a ∈ ends p := by
  cases a <;> simp [pick, ends]

private theorem pick_inj (p : V × V) (h : p.1 ≠ p.2) : Injective (pick p) := by
  rintro (_|_) (_|_) he <;> first | rfl | exact (h he).elim | exact (h he.symm).elim

/-- Disjoint oriented pages, including disjointness between *opposite* sides
of different pages, give a (not necessarily induced) book copy. -/
theorem contains_of_pages [DecidableEq V] {s : ℕ} {x y : V} (hxy : G.Adj x y) (p : Fin s → V × V)
    (hp : ∀ i, Page G x y (p i)) (hd : Pairwise fun i j ↦ Disjoint (ends (p i)) (ends (p j))) :
    D s ⊑ G := by
  let f : BookV s → V := Sum.elim (pick (x,y)) (fun t ↦ pick (p t.1) t.2)
  have edge (q : V × V) (hq : G.Adj q.1 q.2) {a b : Bool} (h : a ≠ b) :
      G.Adj (pick q a) (pick q b) := by
    cases a <;> cases b <;> first | exact (h rfl).elim | exact hq | exact hq.symm
  have cross (i : Fin s) {a b : Bool} (h : a ≠ b) :
      G.Adj (pick (x,y) a) (pick (p i) b) := by
    cases a <;> cases b <;> first | exact (h rfl).elim | exact (hp i).xw | exact (hp i).yz
  have avoid (i : Fin s) (a b : Bool) : pick (x,y) a ≠ pick (p i) b := by
    cases a <;> cases b
    · exact (hp i).xz
    · exact (hp i).xw.ne
    · exact (hp i).yz.ne
    · exact (hp i).yw
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    · exact edge (x,y) hxy h
    · exact cross j h
    · exact (cross i (Ne.symm h)).symm
    · obtain ⟨rfl, hab⟩ := h
      exact edge _ (hp i).zw hab
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    · exact congrArg Sum.inl (pick_inj (x,y) hxy.ne h)
    · exact (avoid j a b h).elim
    · exact (avoid i b a h.symm).elim
    · change pick (p i) a = pick (p j) b at h
      have hij : i = j := by
        by_contra hn
        exact disjoint_left.mp (hd hn) (pick_mem _ a) (h ▸ pick_mem _ b)
      subst j
      exact congrArg (fun c ↦ Sum.inr (i,c)) (pick_inj (p i) (hp i).zw.ne h)

/-- Greedy distinct representatives: after the other `n` choices, at most `n`
vertices are unavailable to the next choice. -/
private theorem greedy {α : Type*} {n : ℕ} (S : Fin n → Finset α)
    (hS : ∀ i, n ≤ (S i).card) : ∃ f : Fin n → α, Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ n ih =>
    obtain ⟨f, hf, hmem⟩ := ih (fun i ↦ S i.succ) (fun i ↦ (Nat.le_succ n).trans (hS i.succ))
    have hlt : (univ.image f).card < (S 0).card := by
      have h := card_image_le (s := univ) (f := f)
      simp only [card_univ, Fintype.card_fin] at h
      exact h.trans_lt (hS 0)
    obtain ⟨a, ha, hnew⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Fin.cons a f, Fin.cons_injective_of_injective ?_ hf, Fin.forall_fin_succ.mpr ?_⟩
    · rintro ⟨i, rfl⟩; exact hnew (mem_image_of_mem _ (mem_univ i))
    · exact ⟨ha, hmem⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Heavy centers from the two orientations of a spine edge count only once.
Choose one side for each center and reserve all centers before picking any partner. -/
theorem card_A_union_le {s L : ℕ} {x y : V} (hs : 1 ≤ s) (hL : 4*s+3 ≤ L)
    (hfree : (D s).Free G) (hxy : G.Adj x y) : (A G L x y ∪ A G L y x).card ≤ s - 1 := by
  classical
  by_contra! hbad
  let U := A G L x y ∪ A G L y x
  have hU : s ≤ U.card := by dsimp [U]; omega
  obtain ⟨c, hc, hcin⟩ := greedy (fun _ : Fin s ↦ U) (fun _ ↦ hU)
  have hor (i : Fin s) := mem_union.mp (hcin i)
  let S (i : Fin s) := if c i ∈ A G L x y then C G x (c i) else C G y (c i)
  have hS (i : Fin s) : L ≤ (S i).card := by
    dsimp only [S]; split_ifs with hi
    · exact ((mem_A G).mp hi).2.2
    · exact ((mem_A G).mp ((hor i).resolve_left hi)).2.2
  let K := insert x (insert y (univ.image c))
  have hK : K.card ≤ s + 2 := by
    have h₁ := card_insert_le x (insert y (univ.image c))
    have h₂ := card_insert_le y (univ.image c)
    have h₃ := card_image_le (s := univ) (f := c)
    simp only [card_univ, Fintype.card_fin] at h₃
    dsimp [K]; omega
  obtain ⟨f, hf, hfin⟩ := greedy (fun i ↦ S i \ K) (by
    intro i
    apply le_trans _ (le_card_sdiff K (S i))
    have := hS i
    omega)
  have fresh (i : Fin s) := mem_sdiff.mp (hfin i)
  have hxf (i : Fin s) : x ≠ f i := by
    intro h; exact (fresh i).2 (h ▸ mem_insert_self ..)
  have hyf (i : Fin s) : y ≠ f i := by
    intro h; exact (fresh i).2 (h ▸ mem_insert_of_mem (mem_insert_self ..))
  have hcf (i j : Fin s) : c i ≠ f j := by
    intro h
    exact (fresh j).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
  let p (i : Fin s) := if c i ∈ A G L x y then (c i, f i) else (f i, c i)
  have hp (i : Fin s) : Page G x y (p i) := by
    by_cases hi : c i ∈ A G L x y
    · obtain ⟨hyc, hh⟩ := (mem_A G).mp hi
      have hm : f i ∈ C G x (c i) := by simpa only [S, if_pos hi] using (fresh i).1
      obtain ⟨ha, hb⟩ := (mem_C G).mp hm
      simpa only [p, if_pos hi] using (show Page G x y (c i, f i) from ⟨hyc, ha, hb, hh.1, hyf i⟩)
    · obtain ⟨hxc, hh⟩ := (mem_A G).mp ((hor i).resolve_left hi)
      have hm : f i ∈ C G y (c i) := by simpa only [S, if_neg hi] using (fresh i).1
      obtain ⟨ha, hb⟩ := (mem_C G).mp hm
      simpa only [p, if_neg hi] using (show Page G x y (f i, c i) from ⟨ha, hxc, hb.symm, hxf i, hh.1⟩)
  have he (i : Fin s) : ends (p i) = {c i, f i} := by
    by_cases hi : c i ∈ A G L x y
    · simp only [p, if_pos hi, ends]
    · simp only [p, if_neg hi, ends, Finset.pair_comm]
  apply hfree (contains_of_pages G hxy p hp ?_)
  intro i j hij
  rw [he i, he j, Finset.disjoint_left]
  intro a hai haj
  simp only [mem_insert, mem_singleton] at hai haj
  rcases hai with rfl|rfl <;> rcases haj with e|e
  · exact hc.ne hij e
  · exact hcf i j e
  · exact hcf j i e.symm
  · exact hf.ne hij e

omit [Fintype V] [DecidableRel G.Adj] in
/-- The internal vertices of a maximal disjoint collection cover all the pages.
A collection of cardinality at least `s` would contain a copy of the book. -/
theorem exists_page_cover {s : ℕ} {x y : V} (hfree : (D s).Free G) (hxy : G.Adj x y)
    (P : Finset (V × V)) (hP : ∀ p ∈ P, Page G x y p) :
    ∃ K : Finset V, K.card ≤ 2 * (s - 1) ∧ ∀ p ∈ P, p.1 ∈ K ∨ p.2 ∈ K := by
  classical
  let family : Finset (Finset (V × V)) := P.powerset.filter fun (M : Finset (V × V)) ↦ (M : Set (V × V)).PairwiseDisjoint ends
  have hnon : family.Nonempty := ⟨∅, by simp [family]⟩
  obtain ⟨M, hmax⟩ := Finset.exists_maximal hnon
  have hM : M ⊆ P := mem_powerset.mp (mem_filter.mp hmax.prop).1
  have hdis : (M : Set (V × V)).PairwiseDisjoint ends := (mem_filter.mp hmax.prop).2
  have hsmall : M.card < s := by
    by_contra! h
    obtain ⟨p, hp, hmem⟩ := greedy (fun _ : Fin s ↦ M) (fun _ ↦ h)
    apply hfree (contains_of_pages G hxy p (fun i ↦ hP _ (hM (hmem i))) ?_)
    exact fun i j hij ↦ hdis (hmem i) (hmem j) (hp.ne hij)
  refine ⟨M.biUnion ends, ?_, ?_⟩
  · calc
      (M.biUnion ends).card ≤ ∑ p ∈ M, (ends p).card := card_biUnion_le
      _ ≤ ∑ _ ∈ M, 2 := sum_le_sum fun _ _ ↦ card_le_two
      _ = 2 * M.card := by simp [Nat.mul_comm]
      _ ≤ 2 * (s-1) := by omega
  · intro p hp
    by_contra! hn
    have hnew (q : V × V) (hq : q ∈ M) : Disjoint (ends p) (ends q) := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hqa
      have haM := mem_biUnion.mpr ⟨q, hq, hqa⟩
      rcases (show a = p.1 ∨ a = p.2 by simpa [ends] using ha) with rfl|rfl
      · exact hn.1 haM
      · exact hn.2 haM
    have hins : insert p M ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hM), ?_⟩
      rw [coe_insert]
      exact hdis.insert fun q hq _ ↦ hnew q hq
    have hpm : p ∈ M := (hmax.le_of_ge hins (subset_insert _ _)) (mem_insert_self ..)
    exact hn.1 (mem_biUnion.mpr ⟨p, hpm, by simp [ends]⟩)

/-- The oriented internal pairs counted by `thinSquareCount`. -/
def thinPairs (L : ℕ) (x y : V) : Finset (V × V) :=
  (G.neighborFinset y ×ˢ G.neighborFinset x).filter fun q ↦
    x ≠ q.1 ∧ y ≠ q.2 ∧ G.Adj q.1 q.2 ∧ (C G x q.1).card < L ∧ (C G y q.2).card < L

theorem mem_thinPairs {L : ℕ} {x y : V} {q : V × V} : q ∈ thinPairs G L x y ↔
    Page G x y q ∧ (C G x q.1).card < L ∧ (C G y q.2).card < L := by
  simp only [thinPairs, mem_filter, mem_product, mem_neighborFinset]
  exact ⟨fun ⟨⟨ha,hb⟩, hc, hd, he, h₁, h₂⟩ ↦ ⟨⟨ha,hb,he,hc,hd⟩,h₁,h₂⟩,
    fun ⟨h,h₁,h₂⟩ ↦ ⟨⟨h.yz,h.xw⟩,h.xz,h.yw,h.zw,h₁,h₂⟩⟩

theorem card_thinPairs (L : ℕ) (x y : V) : (thinPairs G L x y).card = thinSquareCount G L x y := by
  rw [thinPairs, card_filter, sum_product]; rfl

/-- In fact the cover has at most `2*(s-1)` vertices; in each of its two
positions a cover vertex occurs with at most `L` possible other vertices. -/
theorem thinSquareCount_le_pred {s L : ℕ} {x y : V} (hfree : (D s).Free G) (hxy : G.Adj x y) :
    thinSquareCount G L x y ≤ 4 * (s-1) * L := by
  classical
  obtain ⟨K, hK, hcover⟩ := exists_page_cover G hfree hxy (thinPairs G L x y)
    (fun _ h ↦ ((mem_thinPairs G).mp h).1)
  let B (S : Finset V) := if S.card < L then S else ∅
  have hB (S : Finset V) : (B S).card ≤ L := by
    dsimp [B]; split_ifs with h
    · exact h.le
    · simp
  let incident (v : V) := ((B (C G x v)).image fun w ↦ (v,w)) ∪
      ((B (C G y v)).image fun z ↦ (z,v))
  have hdeg (v : V) : (incident v).card ≤ 2 * L := calc
    _ ≤ _ + _ := card_union_le ..
    _ ≤ L + L := Nat.add_le_add (card_image_le.trans (hB _)) (card_image_le.trans (hB _))
    _ = 2 * L := by omega
  have hsub : thinPairs G L x y ⊆ K.biUnion incident := by
    intro q hq
    obtain ⟨hp, h₁, h₂⟩ := (mem_thinPairs G).mp hq
    rcases hcover q hq with h|h
    · refine mem_biUnion.mpr ⟨q.1, h, mem_union_left _ (mem_image.mpr ⟨q.2, ?_, rfl⟩)⟩
      simpa only [B, if_pos h₁] using (mem_C G).mpr ⟨hp.xw, hp.zw⟩
    · refine mem_biUnion.mpr ⟨q.2, h, mem_union_right _ (mem_image.mpr ⟨q.1, ?_, rfl⟩)⟩
      simpa only [B, if_pos h₂] using (mem_C G).mpr ⟨hp.yz, hp.zw.symm⟩
  calc
    thinSquareCount G L x y = (thinPairs G L x y).card := (card_thinPairs G L x y).symm
    _ ≤ (K.biUnion incident).card := card_le_card hsub
    _ ≤ ∑ v ∈ K, (incident v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ K, 2 * L := sum_le_sum fun v _ ↦ hdeg v
    _ = K.card * (2*L) := by simp
    _ ≤ (2*(s-1)) * (2*L) := Nat.mul_le_mul_right _ hK
    _ = 4 * (s-1) * L := by ring

/-- Uniform per-edge thin-square bound; no lower bound on `L` is needed. -/
theorem thinSquareCount_le {s L : ℕ} {x y : V} (hfree : (D s).Free G) (hxy : G.Adj x y) :
    thinSquareCount G L x y ≤ 4 * s * L :=
  (thinSquareCount_le_pred G hfree hxy).trans <|
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))

end E713.Book
