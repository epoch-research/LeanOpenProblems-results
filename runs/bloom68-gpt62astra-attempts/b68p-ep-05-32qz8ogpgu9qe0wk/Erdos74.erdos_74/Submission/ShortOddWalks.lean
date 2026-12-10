import Mathlib

/-!
# A divergent local edge-deletion bound that forces four-colorability

A finite search tree bounds the support needed to witness failure to hit all short odd
walks with `k` edges (`kernel`). Choosing the function `witness` sufficiently slow
therefore gives, at each length cutoff, one small cut that works on the whole graph.

Grow neighborhoods around the accumulated endpoints of these cuts. Each new layer
is bipartite: in the cut graph it lies in a union of balls to which `balls_good`
applies, and restoring the cut edges changes nothing within the layer. Alternating
pairs of colors on the layers gives the four-coloring in `finite_colors`.
-/

open SimpleGraph

namespace Erdos74.Counterexample

section ColoringOnSets
variable {V : Type*}

/-- A two-coloring required to be proper only on the indicated vertex set. -/
def Good2 (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → c v ≠ c w

/-- On each finite vertex set, a bounded edge deletion suffices for a two-coloring. -/
def LocalCut (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, ∃ F : Finset (Sym2 V), F.card ≤ f S.card ∧ Good2 (G.deleteEdges F) S

/-- All closed walks of length at most `L` are even. -/
def NoShort (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ u (w : G.Walk u u), w.length ≤ L → Even w.length

lemma good2_mono {G : SimpleGraph V} {S T : Set V} (h : Good2 G T) (hST : S ⊆ T) :
    Good2 G S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun {_ _} hv hw hadj => hc (hST hv) (hST hw) hadj⟩

lemma good2_iff {G : SimpleGraph V} {S : Set V} : Good2 G S ↔ (G.induce S).Colorable 2 := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨fun v ↦ c v, fun {v w} h ↦ hc v.property w.property h⟩⟩
  · rintro ⟨c⟩
    refine ⟨fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else 0, ?_⟩
    intro v w hv hw h
    simpa only [dif_pos hv, dif_pos hw] using (c.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) h)

lemma even_supported_loop {G : SimpleGraph V} {S : Set V} {v : V} (p : G.Walk v v)
    (hs : ∀ x ∈ p.support, x ∈ S) (hc : Good2 G S) : Even p.length := by
  let q := p.induce S hs
  have hq := (two_colorable_iff_forall_loop_even.mp (good2_iff.mp hc)) _ q
  have hlen : q.length = p.length := by
    rw [← Walk.length_map (Embedding.induce S).toHom q, Walk.map_induce]
    rfl
  rwa [hlen] at hq

end ColoringOnSets

section BoundedTransversals

/-- Bound on the vertex support of a search tree of branching factor `b` and depth `k`. -/
def cost (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => b + b * cost b k

/-- A bounded-width transversal problem with no solution of size k already fails
on a family supported on at most `cost b k` vertices. -/
theorem kernel {A E V : Type*} (es : A → Finset E) (vs : A → Finset V) (b : ℕ)
    (he : ∀ a, (es a).card ≤ b) (hv : ∀ a, (vs a).card ≤ b) (k : ℕ) (P : A → Prop)
    (H : ∀ F : Finset E, F.card ≤ k → ∃ a, P a ∧ ∀ e ∈ es a, e ∉ F) :
    ∃ S : Finset V, S.card ≤ cost b k ∧
      ∀ F : Finset E, F.card ≤ k → ∃ a, P a ∧ vs a ⊆ S ∧ ∀ e ∈ es a, e ∉ F := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨a, ha, _⟩ := H ∅ (by simp)
    refine ⟨vs a, hv a, fun F hF ↦ ⟨a, ha, Finset.Subset.rfl, ?_⟩⟩
    have : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    simp [this]
  | succ k ih =>
    obtain ⟨a, ha, _⟩ := H ∅ (by simp)
    have hchild (e : E) : ∃ S : Finset V, S.card ≤ cost b k ∧
        ∀ F : Finset E, F.card ≤ k →
          ∃ x, (P x ∧ e ∉ es x) ∧ vs x ⊆ S ∧ ∀ t ∈ es x, t ∉ F := by
      apply ih (fun x ↦ P x ∧ e ∉ es x)
      intro F hF
      obtain ⟨x, hx, hm⟩ := H (insert e F) (by grind [Finset.card_insert_le])
      exact ⟨x, ⟨hx, fun he ↦ hm e he (Finset.mem_insert_self ..)⟩,
        fun t ht hF' ↦ hm t ht (Finset.mem_insert_of_mem hF')⟩
    choose T hTc hT using hchild
    refine ⟨vs a ∪ (es a).biUnion T, ?_, ?_⟩
    · calc
        _ ≤ (vs a).card + ((es a).biUnion T).card := Finset.card_union_le _ _
        _ ≤ b + ((es a).card * cost b k) :=
          Nat.add_le_add (hv a) (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hTc e)
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (he a)) _
    · intro F hF
      by_cases h : ∃ e ∈ es a, e ∈ F
      · obtain ⟨e, he, heF⟩ := h
        have hdel : (F.erase e).card ≤ k := by
          have := Finset.card_erase_of_mem heF
          have := Finset.card_pos.mpr ⟨e, heF⟩
          omega
        obtain ⟨x, ⟨hx, hxe⟩, hsub, hmiss⟩ := hT e (F.erase e) hdel
        refine ⟨x, hx, fun v hv ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hsub hv⟩), ?_⟩
        intro t ht htF
        by_cases hte : t = e
        · exact hxe (hte ▸ ht)
        · exact hmiss t ht (Finset.mem_erase.mpr ⟨hte, htF⟩)
      · exact ⟨a, ha, Finset.subset_union_left, fun e he heF ↦ h ⟨e, he, heF⟩⟩

end BoundedTransversals

section ShortWalks
variable {V : Type*} {G : SimpleGraph V}

structure BadWalk (G : SimpleGraph V) (L : ℕ) where
  base : V
  w : G.Walk base base
  len_le : w.length ≤ L
  not_even : ¬ Even w.length

/-- Failure of a global cut for short odd closed walks would have a bounded witness,
contradicting the hypothesized two-coloring after a local cut on that witness. -/
theorem global_short_cut {f : ℕ → ℕ} (hc : LocalCut G f) (k L : ℕ)
    (hf : ∀ n ≤ cost (L + 1) k, f n ≤ k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ NoShort (G.deleteEdges F) L := by
  classical
  by_contra! h
  let E (a : BadWalk G L) := a.w.edges.toFinset
  let W (a : BadWalk G L) := a.w.support.toFinset
  have ecard (a : BadWalk G L) : (E a).card ≤ L + 1 := calc
    _ ≤ a.w.edges.length := List.toFinset_card_le _
    _ ≤ L + 1 := by rw [Walk.length_edges]; exact a.len_le.trans (Nat.le_succ L)
  have wcard (a : BadWalk G L) : (W a).card ≤ L + 1 := calc
    _ ≤ a.w.support.length := List.toFinset_card_le _
    _ ≤ L + 1 := by simpa only [Walk.length_support, Nat.add_le_add_iff_right] using a.len_le
  have nohit (F : Finset (Sym2 V)) (hF : F.card ≤ k) :
      ∃ a : BadWalk G L, True ∧ ∀ e ∈ E a, e ∉ F := by
    have hno := h F hF
    simp only [NoShort, not_forall] at hno
    obtain ⟨v, p, hlen, hodd⟩ := hno
    let w := p.mapLe (G.deleteEdges_le F)
    have hwlen : w.length = p.length := Walk.length_mapLe _ _
    refine ⟨⟨v, w, hwlen ▸ hlen, hwlen ▸ hodd⟩, trivial, ?_⟩
    intro e he
    have hm : e ∈ w.edges := List.mem_toFinset.mp he
    have he' : e ∈ p.edges := by simpa only [w, Walk.edges_mapLe_eq_edges] using hm
    have hem := p.edges_subset_edgeSet he'
    rw [edgeSet_deleteEdges] at hem
    exact hem.2
  obtain ⟨S, hSc, hSm⟩ := kernel E W (L + 1) ecard wcard k (fun _ ↦ True) nohit
  obtain ⟨F, hFc, hcol⟩ := hc S
  obtain ⟨a, _, hsub, hmiss⟩ := hSm F (hFc.trans (hf S.card hSc))
  let p := a.w.toDeleteEdges (F : Set (Sym2 V)) (fun e he ↦ hmiss e (List.mem_toFinset.mpr he))
  have hsup : ∀ x ∈ p.support, x ∈ (S : Set V) := by
    intro x hx
    apply hsub
    apply List.mem_toFinset.mpr
    simpa only [p, Walk.toDeleteEdges, Walk.support_transfer] using hx
  have hpar := even_supported_loop p hsup hcol
  exact a.not_even (by simpa only [p, Walk.toDeleteEdges, Walk.length_transfer] using hpar)

end ShortWalks

section Balls
variable {V : Type*} {G : SimpleGraph V}

/-- A ball defined by actual walks, so that disconnected vertices cannot enter. -/
def near (G : SimpleGraph V) (s : Finset V) (r : ℕ) : Set V :=
  {v | ∃ c ∈ s, ∃ p : G.Walk v c, p.length ≤ r}

lemma near_step {s t : Finset V} {r : ℕ} {v w : V} (ht : s ⊆ t) (hv : v ∈ near G s r)
    (hvw : G.Adj v w) : w ∈ near G t (r + 1) := by
  obtain ⟨c, hc, p, hp⟩ := hv
  exact ⟨c, ht hc, p.cons hvw.symm, by simpa only [Walk.length_cons, Nat.add_le_add_iff_right]⟩

private lemma one_ball (c : V) (r : ℕ) (h : NoShort G (2 * r + 1)) :
    Good2 G (near G {c} r) := by
  classical
  have paths (v : V) (hv : v ∈ near G {c} r) : ∃ p : G.Walk v c, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := hv
    simp only [Finset.mem_singleton] at ha
    subst a
    exact ⟨p, hp⟩
  choose path hp using paths
  let col (v : V) : Fin 2 := if hv : v ∈ near G {c} r then ⟨(path v hv).length % 2, by omega⟩ else 0
  refine ⟨col, ?_⟩
  intro x y hx hy hxy he
  have heq : (path x hx).length % 2 = (path y hy).length % 2 := by
    simpa only [col, dif_pos hx, dif_pos hy] using congrArg Fin.val he
  let w := (path x hx).reverse.append ((path y hy).cons hxy)
  have hw : w.length = (path x hx).length + ((path y hy).length + 1) := by simp [w]
  have hx' := hp x hx; have hy' := hp y hy
  have heven := h c w (by rw [hw]; omega)
  rw [Nat.even_iff, hw] at heven
  omega

/-- A union of k balls in a graph with no short odd closed walk is bipartite.
Merge a close pair of centers (increasing the radius), or split off an isolated ball. -/
theorem balls_good (s : Finset V) (r : ℕ) (H : NoShort G ((2 * r + 1) * 3 ^ s.card)) :
    Good2 G (near G s r) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨fun _ ↦ 0, fun {_ _} hv _ _ ↦ ?_⟩
    simp [near] at hv
  | @insert c s hcs ih =>
    let B := (2 * r + 1) * 3 ^ (insert c s).card
    have hB : B = (2 * r + 1) * 3 ^ s.card * 3 := by
      simp only [B, Finset.card_insert_of_notMem hcs, pow_succ, Nat.mul_assoc]
    have hsmall : (2 * r + 1) ≤ B := by
      dsimp [B]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    by_cases h : ∃ d ∈ s, ∃ p : G.Walk c d, p.length ≤ 2 * r + 1
    · obtain ⟨d, hd, p, hp⟩ := h
      have hbig : (2 * (3 * r + 1) + 1) * 3 ^ s.card = B := by rw [hB]; ring
      have hIH := ih (3 * r + 1) (by simpa only [hbig] using H)
      apply good2_mono hIH
      rintro v ⟨e, he, q, hq⟩
      rcases Finset.mem_insert.mp he with he | he
      · subst e
        exact ⟨d, hd, q.append p, by rw [Walk.length_append]; omega⟩
      · exact ⟨e, he, q, by omega⟩
    · obtain ⟨c₁, h₁⟩ := one_ball c r (fun u p hp ↦ H u p (hp.trans hsmall))
      have hsmall' : (2 * r + 1) * 3 ^ s.card ≤ B := by rw [hB]; omega
      obtain ⟨c₂, h₂⟩ := ih r (fun u p hp ↦ H u p (hp.trans hsmall'))
      let T := near G {c} r
      have part {v : V} (hv : v ∈ near G (insert c s) r) (hn : v ∉ T) : v ∈ near G s r := by
        obtain ⟨e, he, p, hp⟩ := hv
        rcases Finset.mem_insert.mp he with rfl | he
        · exact False.elim (hn ⟨e, Finset.mem_singleton_self _, p, hp⟩)
        · exact ⟨e, he, p, hp⟩
      have sep {v w : V} (hv : v ∈ T) (hw : w ∈ near G s r) : ¬ G.Adj v w := by
        obtain ⟨e, he, p, hp⟩ := hv
        obtain ⟨d, hd, q, hq⟩ := hw
        have : e = c := Finset.mem_singleton.mp he
        subst e
        intro h'
        exact h ⟨d, hd, p.reverse.append (q.cons h'), by simp only [Walk.length_reverse, Walk.length_append, Walk.length_cons]; omega⟩
      refine ⟨fun v ↦ if v ∈ T then c₁ v else c₂ v, ?_⟩
      intro v w hv hw h'
      by_cases hvt : v ∈ T <;> by_cases hwt : w ∈ T
      · simpa only [if_pos hvt, if_pos hwt] using h₁ hvt hwt h'
      · exact False.elim (sep hvt (part hw hwt) h')
      · exact False.elim (sep hwt (part hv hvt) h'.symm)
      · simpa only [if_neg hvt, if_neg hwt] using h₂ (part hv hvt) (part hw hwt) h'

end Balls

section EndpointNeighborhoods
variable {V : Type*} {G : SimpleGraph V}

noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by
  classical exact F.biUnion Sym2.toFinset

/-- Endpoints of *all* cuts up to and including stage `i`. -/
noncomputable def centers (F : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i + 1)).biUnion (fun j ↦ ends (F j))

def capacity (i : ℕ) := (i + 1) * ((i + 1) * 2)
def L (i : ℕ) := (2 * (i + 1) + 1) * 3 ^ (capacity (i + 1))

lemma le_L (i : ℕ) : i ≤ L i := by
  exact (show i ≤ 2 * (i + 1) + 1 by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

lemma left_mem_ends {F : Finset (Sym2 V)} {v w : V} (h : s(v, w) ∈ F) : v ∈ ends F := by
  classical
  simp only [ends, Finset.mem_biUnion]
  exact ⟨s(v, w), h, by simp⟩

lemma ends_sub_centers (F : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : i ≤ j) : ends (F i) ⊆ centers F j := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hx⟩

lemma centers_mono (F : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : i ≤ j) : centers F i ⊆ centers F j := by
  classical
  intro x hx
  obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp (show x ∈ (Finset.range (i + 1)).biUnion (fun j ↦ ends (F j)) from hx)
  exact ends_sub_centers F ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans h) hx

lemma centers_bound (F : ℕ → Finset (Sym2 V)) (hc : ∀ i, (F i).card ≤ i + 1) (i : ℕ) :
    (centers F i).card ≤ capacity i := by
  classical
  have h (j : ℕ) : (ends (F j)).card ≤ (F j).card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    simp only [Sym2.card_toFinset]
    split <;> decide
  have hj (j : ℕ) (hj : j ∈ Finset.range (i + 1)) : (ends (F j)).card ≤ (i + 1) * 2 :=
    (h j).trans (Nat.mul_le_mul_right _ ((hc j).trans (Finset.mem_range.mp hj)))
  simpa only [centers, Finset.card_range, capacity] using
    (Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) (fun j ↦ ends (F j)) ((i + 1) * 2) hj)

lemma mem_near_self {s : Finset V} {r : ℕ} {v : V} (h : v ∈ s) : v ∈ near G s r :=
  ⟨v, h, .nil, Nat.zero_le _⟩

/-- Clipping at the first deleted edge retains a center; this requires *both* endpoints. -/
lemma near_cut {F : Finset (Sym2 V)} {s : Finset V} (hs : ends F ⊆ s) (r : ℕ) :
    near G s r ⊆ near (G.deleteEdges F) s r := by
  classical
  have aux {u v : V} (p : G.Walk u v) (hv : v ∈ s) :
      ∃ c ∈ s, ∃ q : (G.deleteEdges F).Walk u c, q.length ≤ p.length := by
    induction p with
    | nil => exact ⟨_, hv, .nil, le_rfl⟩
    | @cons v w u h p ih =>
      by_cases hF : s(v, w) ∈ F
      · exact ⟨v, hs (left_mem_ends hF), .nil, Nat.zero_le _⟩
      · obtain ⟨c, hc, q, hq⟩ := ih hv
        exact ⟨c, hc, q.cons (SimpleGraph.deleteEdges_adj.mpr ⟨h, hF⟩), Nat.add_le_add_right hq 1⟩
  rintro u ⟨v, hv, p, hp⟩
  obtain ⟨c, hc, q, hq⟩ := aux p hv
  exact ⟨c, hc, q, hq.trans hp⟩

/-- Color the next neighborhood in the graph with the current cut removed, then
restrict to the new layer: it contains no endpoint of the removed edges. -/
lemma good_band (F : ℕ → Finset (Sym2 V)) (hc : ∀ i, (F i).card ≤ i + 1)
    (hn : ∀ i, NoShort (G.deleteEdges (F i)) (L i)) (i : ℕ) :
    Good2 G (near G (centers F (i + 1)) (i + 1) \ near G (centers F i) i) := by
  have hlen : (2 * (i + 1) + 1) * 3 ^ (centers F (i + 1)).card ≤ L i := by
    unfold L
    gcongr <;> first | decide | exact centers_bound F hc _
  obtain ⟨c, hcol⟩ := balls_good (centers F (i + 1)) (i + 1)
    (G := G.deleteEdges (F i)) (fun u p hp ↦ hn i u p (hp.trans hlen))
  have hnear := near_cut (G := G) (ends_sub_centers F (Nat.le_succ i)) (i + 1)
  refine ⟨c, ?_⟩
  intro v w hv hw hadj
  apply hcol (hnear hv.1) (hnear hw.1)
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hadj, fun h' ↦ hv.2 (mem_near_self (ends_sub_centers F le_rfl (left_mem_ends h')))⟩

end EndpointNeighborhoods

section Layers
variable {V : Type*} {G : SimpleGraph V}

/-- Four-color bands of a growing neighborhood, allowing components outside all bands. -/
lemma layer_color (U : ℕ → Set V)
    (hstep : ∀ i ⦃v w⦄, v ∈ U i → G.Adj v w → w ∈ U (i + 1))
    (hband : ∀ i, Good2 G {v | v ∈ U i ∧ ∀ j < i, v ∉ U j})
    (hout : Good2 G {v | ∀ i, v ∉ U i}) : G.Colorable 4 := by
  classical
  choose c hc using hband
  obtain ⟨d, hd⟩ := hout
  let covered (v : V) := ∃ i, v ∈ U i
  let rank (v : V) := if h : covered v then Nat.find h else 0
  have here {v : V} (h : covered v) : v ∈ U (rank v) ∧ ∀ j < rank v, v ∉ U j := by
    simp only [rank, dif_pos h]
    exact ⟨Nat.find_spec h, fun _ hj ↦ Nat.find_min h hj⟩
  have minr {v : V} {i : ℕ} (h : v ∈ U i) : rank v ≤ i := by
    have h' : covered v := ⟨i, h⟩
    simp only [rank, dif_pos h']
    exact Nat.find_min' _ h
  have cov_adj {v w : V} (h : covered v) (ha : G.Adj v w) : covered w :=
    ⟨rank v + 1, hstep _ (here h).1 ha⟩
  let col (v : V) : Fin 4 := if h : covered v then
      ⟨2 * (rank v % 2) + (c (rank v) v).val, by have := (c (rank v) v).isLt; omega⟩
    else ⟨(d v).val, by have := (d v).isLt; omega⟩
  refine ⟨⟨col, ?_⟩⟩
  intro v w ha hcol
  have he := congrArg Fin.val hcol
  by_cases hv : covered v
  · have hw := cov_adj hv ha
    simp only [col, dif_pos hv, dif_pos hw] at he
    have h₁ := minr (hstep (rank v) (here hv).1 ha)
    have h₂ := minr (hstep (rank w) (here hw).1 ha.symm)
    have cv := (c (rank v) v).isLt
    have cw := (c (rank w) w).isLt
    have eqr : rank v = rank w := by omega
    have prop : w ∈ U (rank v) ∧ ∀ j < rank v, w ∉ U j := eqr ▸ here hw
    apply hc (rank v) (here hv) prop ha
    apply Fin.ext
    rw [← eqr] at he
    omega
  · have hw : ¬covered w := fun hh ↦ hv (cov_adj hh ha.symm)
    simp only [col, dif_neg hv, dif_neg hw] at he
    exact hd (fun i hi ↦ hv ⟨i, hi⟩) (fun i hi ↦ hw ⟨i, hi⟩) ha (Fin.ext he)

end Layers

section DivergentFunction
open Filter

/-- The maximum of the cutoff and i is used, so no growth lemmas for the explicit
  graph estimates are required. -/
noncomputable def slow (B : ℕ → ℕ) (n : ℕ) := sInf {i : ℕ | n ≤ max i (B i)}

lemma slow_le (B : ℕ → ℕ) {n i : ℕ} (h : n ≤ B i) : slow B n ≤ i :=
  Nat.sInf_le (s := {i : ℕ | n ≤ max i (B i)}) (h.trans (le_max_right ..))

lemma slow_div (B : ℕ → ℕ) : Tendsto (slow B) atTop atTop := by
  classical
  apply tendsto_atTop_atTop.mpr
  intro k
  let M := (Finset.range (k + 1)).sup fun j ↦ max j (B j)
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  have hnemp : Set.Nonempty {i : ℕ | n ≤ max i (B i)} := ⟨n, le_max_left n (B n)⟩
  have hh : n ≤ max (slow B n) (B (slow B n)) := Nat.sInf_mem hnemp
  by_contra! hlt
  have hb : max (slow B n) (B (slow B n)) ≤ M :=
    Finset.le_sup (f := fun j ↦ max j (B j)) (Finset.mem_range.mpr (by omega))
  omega

end DivergentFunction

section FourColorability
variable {V : Type*} {G : SimpleGraph V}

/-- The diverging counterexample function. -/
noncomputable def witness (n : ℕ) : ℕ := (slow (fun i ↦ cost (L i + 1) (i + 1)) n) + 1

lemma witness_div : Filter.Tendsto witness Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) (slow_div _)

/-- Every graph satisfying the edge-deletion bound for this f has a four-coloring. -/
theorem finite_colors (h : LocalCut G witness) : G.Colorable 4 := by
  classical
  have hcuts (i : ℕ) : ∃ F : Finset (Sym2 V), F.card ≤ i + 1 ∧ NoShort (G.deleteEdges F) (L i) :=
    global_short_cut h (i + 1) (L i) (fun _ hn ↦ Nat.succ_le_succ (slow_le _ hn))
  choose F hc hn using hcuts
  let U (i : ℕ) := near G (centers F i) i
  have hU₀ : U 0 ⊆ (centers F 0 : Set V) := by
    rintro v ⟨c, hc, p, hp⟩
    have heq : v = c := Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)
    exact heq ▸ hc
  have base : Good2 G (centers F 0 : Set V) := by
    apply good2_iff.mpr
    apply Colorable.mono _ (G.induce (centers F 0 : Set V)).colorable_of_fintype
    simpa using (show (centers F 0).card ≤ 2 from centers_bound F hc 0)
  apply layer_color U
  · intro i v w hv h'
    exact near_step (centers_mono F (Nat.le_succ i)) hv h'
  · intro i
    cases i with
    | zero =>
      exact good2_mono base (fun _ hv ↦ hU₀ hv.1)
    | succ i =>
      apply good2_mono (good_band F hc hn i)
      rintro v ⟨hv, hm⟩
      exact ⟨hv, hm i (Nat.lt_succ_self _)⟩
  · -- A walk outside every layer avoids every cut. Use the cutoff indexed by its length.
    let out := {v : V | ∀ i, v ∉ U i}
    change Good2 G out
    apply good2_iff.mpr (two_colorable_iff_forall_loop_even.mpr ?_)
    intro v w
    let i := w.length
    let φ : G.induce out →g G.deleteEdges (F i) := ⟨Subtype.val, fun {a b} ha ↦ by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨ha, fun hF ↦ ?_⟩
      exact a.prop i (mem_near_self (ends_sub_centers F le_rfl (left_mem_ends hF)))⟩
    have hpar := hn i _ (w.map φ) (by rw [Walk.length_map]; exact le_L i)
    simpa only [Walk.length_map] using hpar

end FourColorability

end Erdos74.Counterexample
