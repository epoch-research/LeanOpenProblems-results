import Mathlib

/-!
# A slow local edge-deletion bound forces four-colorability

For the budget `slowBudget`, local bipartizing cuts on finite vertex sets give global
sets of at most `k` edges blocking odd closed walks up to length `lengthScale k`.
To obtain each such blocker we use a finite branching argument on walk edge sets.

In each connected component, put a vertex in layer `i` if `i` is the first radius
at which its ball reaches a center (a root or an endpoint of a blocker up to index `i`).
The size of the center set is controlled, so short-walk blocking makes each layer
bipartite. The parity of the layer provides a second color bit.
-/

open SimpleGraph Filter

namespace Erdos74Obstruction

variable {V : Type*}

/-- On each finite vertex set there is a two-coloring with at most `f s.card` exceptions. -/
def LocalCut (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ s : Finset V, ∃ d : Finset (Sym2 V), d.card ≤ f s.card ∧ ∃ c : V → Fin 2,
  ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → s(x, y) ∉ d → c x ≠ c y

/-! ## A finite certificate for the nonexistence of a small hitting set -/

def poolSize (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * poolSize L k

/-- If no `k` elements hit every member of the rank-`L` family `C`, there is already
an obstruction supported on a bounded finite pool. Branch on a chosen member of `C`. -/
theorem pool {α : Type*} (L k : ℕ) (C : Set (Finset α))
    (bound : ∀ b ∈ C, b.card ≤ L)
    (miss : ∀ d : Finset α, d.card ≤ k → ∃ b ∈ C, Disjoint d b) :
    ∃ p : Finset α, p.card ≤ poolSize L k ∧ ∀ d : Finset α, d.card ≤ k →
      ∃ b ∈ C, b ⊆ p ∧ Disjoint d b := by
  classical
  induction k generalizing C with
  | zero =>
    obtain ⟨b, hb, _⟩ := miss ∅ (by simp)
    refine ⟨b, bound b hb, fun d hd => ?_⟩
    have : d = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨b, hb, Finset.Subset.rfl, by simp [this]⟩
  | succ k ih =>
    obtain ⟨b, hb, _⟩ := miss ∅ (by simp)
    have children (e : b) : ∃ p : Finset α, p.card ≤ poolSize L k ∧
        ∀ d : Finset α, d.card ≤ k → ∃ b' ∈ C, e.val ∉ b' ∧ b' ⊆ p ∧ Disjoint d b' := by
      let C' : Set (Finset α) := {b' | b' ∈ C ∧ e.val ∉ b'}
      obtain ⟨p, hp, hp'⟩ := ih C' (fun x hx => bound x hx.1) (by
        intro d hd
        obtain ⟨b', hb', hdis⟩ := miss (insert e.val d) ((Finset.card_insert_le ..).trans (by omega))
        refine ⟨b', ⟨hb', ?_⟩, hdis.mono_left (Finset.subset_insert ..)⟩
        exact fun he => Finset.disjoint_left.mp hdis (Finset.mem_insert_self ..) he)
      refine ⟨p, hp, fun d hd => ?_⟩
      obtain ⟨b', hb', hsub, hdis⟩ := hp' d hd
      exact ⟨b', hb'.1, hb'.2, hsub, hdis⟩
    choose p hp hp' using children
    let t := b.attach.biUnion p
    refine ⟨b ∪ t, ?_, fun d hd => ?_⟩
    · calc
        (b ∪ t).card ≤ b.card + t.card := Finset.card_union_le ..
        _ ≤ L + L * poolSize L k := by
          have h := Finset.card_biUnion_le_card_mul b.attach p (poolSize L k) (fun e _ => hp e)
          rw [Finset.card_attach] at h
          exact Nat.add_le_add (bound b hb) (h.trans (Nat.mul_le_mul_right _ (bound b hb)))
    · by_cases h : Disjoint d b
      · exact ⟨b, hb, Finset.subset_union_left, h⟩
      obtain ⟨e, he, heb⟩ := Finset.not_disjoint_iff.mp h
      have hd' : (d.erase e).card ≤ k := by rw [Finset.card_erase_of_mem he]; omega
      obtain ⟨b', hb', hnot, hsub, hdis⟩ := hp' ⟨e, heb⟩ _ hd'
      refine ⟨b', hb', hsub.trans ((Finset.subset_biUnion_of_mem p (b.mem_attach ⟨e, heb⟩)).trans Finset.subset_union_right), ?_⟩
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      exact Finset.disjoint_left.mp hdis (Finset.mem_erase.mpr ⟨fun hxe => hnot (hxe ▸ hxb), hx⟩) hxb

/-- Length up to which block `k` will meet every odd closed walk. -/
def lengthScale (k : ℕ) := 100 * (k + 2) ^ 3

def threshold (k : ℕ) := max k (2 * poolSize (lengthScale k) k)

/-! ## Bipartizing a union of balls when short odd closed walks are absent -/

def EvenUpTo (G : SimpleGraph V) (L : ℕ) :=
  ∀ x (p : G.Walk x x), p.length ≤ L → p.length % 2 = 0

def Near (G : SimpleGraph V) (s : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ u ∈ s, ∃ p : G.Walk v u, p.length ≤ r

/-- Deletions internal to the centers cannot increase the distance to the center set. -/
theorem near_delete {G : SimpleGraph V} {s : Finset V} {D : Finset (Sym2 V)}
    (hd : ∀ e ∈ D, ∀ x ∈ e, x ∈ s) {r : ℕ} {v : V} (h : Near G s r v) :
    Near (G.deleteEdges (D : Set _)) s r v := by
  classical
  obtain ⟨u, hu, p, hp⟩ := h
  induction p generalizing r with
  | nil => exact ⟨_, hu, .nil, by simp⟩
  | @cons x y z hxy p ih =>
    by_cases he : s(x, y) ∈ D
    · exact ⟨_, hd _ he _ (by simp), .nil, by simp⟩
    · have hpp : Near (G.deleteEdges (D : Set _)) s p.length y := by
        apply ih
        all_goals first | exact hu | rfl
      obtain ⟨u', hu', q, hq⟩ := hpp
      exact ⟨_, hu', q.cons (show (G.deleteEdges (D : Set _)).Adj x y from deleteEdges_adj.mpr ⟨hxy, he⟩), by
        simp only [Walk.length_cons] at hp ⊢; omega⟩

private def centerGraph (G : SimpleGraph V) (s : Finset V) (r : ℕ) : SimpleGraph s where
  Adj x y := x ≠ y ∧ ∃ p : G.Walk x.val y.val, p.length ≤ 2 * r + 1
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ => ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨by simp⟩

private theorem lift_center {G : SimpleGraph V} {s : Finset V} {r : ℕ} {a b : s}
    (p : (centerGraph G s r).Walk a b) :
    ∃ q : G.Walk a.val b.val, q.length ≤ p.length * (2 * r + 1) := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons ha p ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨t, ht⟩ := ha.2
    refine ⟨t.append q, ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.add_mul] at *
    omega

/-- A union of `s.card` radius-`r` balls is bipartite if short odd closed walks are absent.
Connect centers at distance at most `2 * r + 1`; route each point to its center-component's root. -/
theorem near_color (G : SimpleGraph V) (s : Finset V) (r L : ℕ)
    (hL : 2 * (s.card * (2 * r + 1) + r) + 1 ≤ L) (hEven : EvenUpTo G L) :
    ∃ c : V → Fin 2, ∀ x y, Near G s r x → Near G s r y → G.Adj x y → c x ≠ c y := by
  classical
  let T := centerGraph G s r
  let A := {v | Near G s r v}
  have hPath (v : A) : ∃ a : s, ∃ p : G.Walk v.val a.val, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := v.prop; exact ⟨⟨_, ha⟩, p, hp⟩
  choose a p hp using hPath
  let cc (v : A) := T.connectedComponentMk (a v)
  let root (v : A) := (cc v).out
  have hroot (v : A) : T.Reachable (a v) (root v) :=
    ConnectedComponent.exact (Quot.out_eq (cc v)).symm
  have hQ (v : A) : ∃ q : G.Walk v.val (root v).val, q.length ≤ s.card * (2 * r + 1) + r := by
    obtain ⟨t⟩ := hroot v
    let t' := t.toPath
    have hlen := t'.prop.length_lt
    rw [Fintype.card_coe] at hlen
    obtain ⟨u, hu⟩ := lift_center t'.val
    exact ⟨(p v).append u, by
      rw [Walk.length_append]; have hl := Nat.mul_le_mul_right (2 * r + 1) hlen.le
      have := hp v; omega⟩
  choose q hq using hQ
  let c (v : V) : Fin 2 := if h : v ∈ A then ⟨(q ⟨v, h⟩).length % 2, by omega⟩ else 0
  refine ⟨c, fun x y hx hy hxy hsame => ?_⟩
  let vx : A := ⟨x, hx⟩
  let vy : A := ⟨y, hy⟩
  have hcc : cc vx = cc vy := by
    change T.connectedComponentMk _ = T.connectedComponentMk _
    by_cases he : a vx = a vy
    · rw [he]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    refine ⟨he, ⟨(p vx).reverse.append ((p vy).cons hxy), ?_⟩⟩
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
    have := hp vx; have := hp vy; omega
  have hr : (root vx).val = (root vy).val := congrArg (fun (t : T.ConnectedComponent) => t.out.val) hcc
  let px : G.Walk x (root vy).val := (q vx).copy rfl hr
  have hxlen : px.length = (q vx).length := by simp [px]
  let w : G.Walk x x := ((q vy).cons hxy).append px.reverse
  have hw : w.length = (q vy).length + 1 + (q vx).length := by simp [w, hxlen]; omega
  have heven := hEven x w (by rw [hw]; have := hq vx; have := hq vy; omega)
  have hval := congrArg Fin.val hsame
  simp only [c, dif_pos (show x ∈ A from hx), dif_pos (show y ∈ A from hy)] at hval
  change (q vx).length % 2 = (q vy).length % 2 at hval
  omega

/-! ## Passing from local cuts to a blocker for all short odd closed walks -/

open Classical in
noncomputable def ends (d : Finset (Sym2 V)) := d.biUnion Sym2.toFinset

theorem ends_mem {d : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ d) {x : V}
    (hx : x ∈ e) : x ∈ ends d := by
  classical
  exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩

theorem ends_card (d : Finset (Sym2 V)) : (ends d).card ≤ d.card * 2 := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro e _; rw [Sym2.card_toFinset]; split <;> decide

private theorem parity {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (c : V → Fin 2)
    (hc : ∀ u v, s(u, v) ∈ p.edges → c u ≠ c v) : ((c x).val + p.length) % 2 = (c y).val := by
  induction p with
  | nil => simpa only [Walk.length_nil, Nat.add_zero] using Nat.mod_eq_of_lt (c _).isLt
  | @cons u v w huv p ih =>
    have hnext : c u ≠ c v := hc u v (by simp)
    have hval : (c u).val ≠ (c v).val := fun he => hnext (Fin.ext he)
    have hrest := ih (fun a b hab => hc a b (by simp [hab]))
    simp only [Walk.length_cons]
    have hu := (c u).isLt; have hv := (c v).isLt; omega

/-- Turn local edge-deletion budgets into one graph-wide blocker of short odd closed walks. -/
theorem blocksFromCuts {G : SimpleGraph V} (k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ threshold k → ∃ d : Finset (Sym2 V), d.card ≤ k ∧
      ∃ c : V → Fin 2, ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → s(x, y) ∉ d → c x ≠ c y) :
    ∃ d : Finset (Sym2 V), d.card ≤ k ∧ EvenUpTo (G.deleteEdges (d : Set _)) (lengthScale k) := by
  classical
  let L := lengthScale k
  let C : Set (Finset (Sym2 V)) := {b | ∃ (x : V) (p : G.Walk x x),
    p.length ≤ L ∧ p.length % 2 ≠ 0 ∧ p.edges.toFinset = b}
  have hbound : ∀ b ∈ C, b.card ≤ L := by
    rintro _ ⟨x, p, hp, _, rfl⟩
    exact p.edges.toFinset_card_le.trans (p.length_edges ▸ hp)
  by_contra! hno
  have hmiss : ∀ d : Finset (Sym2 V), d.card ≤ k → ∃ b ∈ C, Disjoint d b := by
    intro d hd
    have he := hno d hd
    simp only [EvenUpTo, not_forall, exists_prop] at he
    obtain ⟨x, p, hp, ho⟩ := he
    have hdel := G.deleteEdges_le (d : Set _)
    let q := p.transfer G (fun e he => (SimpleGraph.edgeSet_mono hdel) (p.edges_subset_edgeSet he))
    have eqe : q.edges = p.edges := p.edges_transfer _
    have eql : q.length = p.length := p.length_transfer _
    refine ⟨p.edges.toFinset, ⟨x, q, eql ▸ hp, eql ▸ ho, by rw [eqe]⟩, ?_⟩
    apply Finset.disjoint_left.mpr
    intro e hed heb
    have hmem := p.edges_subset_edgeSet (List.mem_toFinset.mp heb)
    rw [edgeSet_deleteEdges] at hmem
    exact hmem.2 hed
  obtain ⟨P, hP, hw⟩ := pool L k C hbound hmiss
  have hc : (ends P).card ≤ threshold k := (ends_card P).trans (by
    change _ ≤ max k (2 * poolSize L k)
    exact (by omega : P.card * 2 ≤ 2 * poolSize L k).trans (le_max_right ..))
  obtain ⟨d, hd, c, hproper⟩ := h (ends P) hc
  obtain ⟨b, ⟨x, p, hp, hodd, heq⟩, hb, hdis⟩ := hw d hd
  have hp2 := parity p c (by
    intro u v he
    have heb : s(u, v) ∈ b := heq ▸ List.mem_toFinset.mpr he
    have hep := hb heb
    exact hproper _ (ends_mem hep (Sym2.mem_mk_left ..)) _ (ends_mem hep (Sym2.mem_mk_right ..))
      (p.adj_of_mem_edges he) (fun hed => Finset.disjoint_left.mp hdis hed heb))
  have hx := (c x).isLt
  omega

/-! ## Layer coloring, with a separate root in each component -/

private theorem colorLevels {V : Type*} (G : SimpleGraph V) (level : V → ℕ)
    (hs : ∀ {x y}, G.Adj x y → level y ≤ level x + 1)
    (hc : ∀ i, ∃ c : V → Fin 2, ∀ x y, level x = i → level y = i → G.Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose c prop using hc
  let f (v : V) : Fin 2 × Fin 2 := (⟨level v % 2, by omega⟩, c (level v) v)
  have proper : G.Coloring (Fin 2 × Fin 2) := Coloring.mk f (by
    intro x y h same
    have fst := congrArg (fun q : Fin 2 × Fin 2 => q.1.val) same
    change level x % 2 = level y % 2 at fst
    have lxy : level x = level y := by have := hs h; have := hs h.symm; omega
    have snd := congrArg Prod.snd same
    change c (level x) x = c (level y) y at snd
    rw [← lxy] at snd
    exact (prop _ x y rfl lxy.symm h) snd)
  simpa using proper.colorable

/-- One permanent root per component exhausts even an uncountable vertex type. -/
theorem directFour {V : Type*} (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (size : ∀ i, (D i).card ≤ i)
    (blocked : ∀ i, EvenUpTo (G.deleteEdges (D i : Set _)) (lengthScale i)) : G.Colorable 4 := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨root, hr⟩ := C.nonempty_supp
  let U (i : ℕ) := (Finset.range (i + 1)).biUnion (fun j => ends (D j))
  let S (i : ℕ) := insert root (U i)
  have inc (i : ℕ) : S i ⊆ S (i + 1) := by
    apply Finset.insert_subset_insert
    apply Finset.biUnion_subset_biUnion_of_subset_left
    apply Finset.range_mono; omega
  have sc (i : ℕ) : (S i).card ≤ 1 + (i + 1) * (2 * i) := by
    have bound : (U i).card ≤ (i + 1) * (2 * i) := by
      simpa only [U, Finset.card_range] using Finset.card_biUnion_le_card_mul
        (Finset.range (i + 1)) (fun j => ends (D j)) (2 * i) (by
          intro j hj; have := Finset.mem_range.mp hj; have := ends_card (D j); have := size j; omega)
    have := Finset.card_insert_le root (U i)
    dsimp only [S]; omega
  have endpoints {i j : ℕ} (hij : i ≤ j) {e : Sym2 V} (he : e ∈ D i) {x : V} (hx : x ∈ e) :
      x ∈ S j := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (by omega), ends_mem he hx⟩)
  have covered (x : C) : ∃ i, Near G (S i) i x.val := by
    obtain ⟨p⟩ := C.reachable_of_mem_supp x.prop hr
    exact ⟨p.length, root, Finset.mem_insert_self .., p, le_rfl⟩
  let level (x : C) := Nat.find (covered x)
  have here (x : C) : Near G (S (level x)) (level x) x.val := Nat.find_spec (covered x)
  apply colorLevels C.toSimpleGraph level
  · intro x y hxy
    obtain ⟨a, ha, p, hp⟩ := here x
    apply Nat.find_min' (covered y)
    exact ⟨a, inc _ ha, p.cons hxy.symm, by change p.length + 1 ≤ level x + 1; omega⟩
  intro j
  cases j with
  | zero =>
    have h0 : D 0 = ∅ := Finset.card_eq_zero.mp (by have := size 0; omega)
    have he : EvenUpTo G (lengthScale 0) := by simpa [h0] using blocked 0
    obtain ⟨c, hc⟩ := near_color G (S 0) 0 (lengthScale 0) (by
      have h0 := sc 0; norm_num [lengthScale] at h0 ⊢; omega) he
    exact ⟨fun x => c x.val, fun x y hx hy hxy => hc _ _ (hx ▸ here x) (hy ▸ here y) hxy⟩
  | succ i =>
    let H := G.deleteEdges (D i : Set _)
    have hL : 2 * ((S (i + 1)).card * (2 * (i + 1) + 1) + (i + 1)) + 1 ≤ lengthScale i := by
      have hm := Nat.mul_le_mul_right (2 * (i + 1) + 1) (sc (i + 1))
      unfold lengthScale; nlinarith
    obtain ⟨c, hc⟩ := near_color H (S (i + 1)) (i + 1) (lengthScale i) hL (blocked i)
    -- Every deleted edge has its endpoints among the centers, so we can still reach
    -- a center within the same radius after deleting these edges.
    have part (x : C) (hx : level x = i + 1) : Near H (S (i + 1)) (i + 1) x.val :=
      near_delete (fun _ hd _ hx => endpoints (by omega) hd hx) (hx ▸ here x)
    refine ⟨fun x => c x.val, fun x y hx hy hxy => hc _ _ (part x hx) (part y hy) ?_⟩
    -- On the new layer we have not deleted any edge: such an endpoint has level ≤ i.
    refine deleteEdges_adj.mpr ⟨hxy, fun hed => ?_⟩
    have : level x ≤ i := Nat.find_min' (covered x)
      ⟨x.val, endpoints le_rfl hed (Sym2.mem_mk_left ..), .nil, by simp⟩
    omega

/-! ## An explicit slow budget -/

/-- Floor-logarithms, with natural-number subtraction (and log 0 = 0). -/
def slowBudget (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n) - 6

theorem tendsto_slowBudget : Tendsto slowBudget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨2 ^ (2 ^ (b + 6)), fun n hn ↦ ?_⟩
  have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h₂ := Nat.le_log_of_pow_le (by decide : 1 < 2) h₁
  unfold slowBudget
  omega

private lemma pool_le (L k : ℕ) : poolSize L k + 1 ≤ (L + 1) ^ (k + 1) := by
  induction k with
  | zero => simp [poolSize]
  | succ k ih =>
    change L + L * poolSize L k + 1 ≤ (L + 1) ^ ((k + 1) + 1)
    rw [pow_succ]
    calc
      _ ≤ (poolSize L k + 1) * (L + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private lemma scale_le (k : ℕ) : lengthScale k + 1 ≤ 2 ^ (3 * (k + 1) + 7) := by
  have hk : k + 2 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hh := Nat.pow_le_pow_left hk 3
  have pos : 0 < (2 ^ (k + 1)) ^ 3 := by positivity
  rw [pow_add, Nat.mul_comm 3, pow_mul]
  unfold lengthScale
  norm_num
  nlinarith

private lemma sq_le (k : ℕ) : (k + 4) ^ 2 ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (k + 1 + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
      calc
        _ ≤ (k + 1 + 4) ^ 2 + (k ^ 2 + 6 * k + 7) := Nat.le_add_right ..
        _ = _ := by ring
    calc
      _ ≤ _ := h
      _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1 + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ (2 : ℕ) (k + 4), Nat.mul_comm]

/-- The tree of candidate odd walks fits below this elementary double exponential. -/
lemma threshold_upper (k : ℕ) : threshold k ≤ 2 ^ (2 ^ (k + 6)) := by
  have hb : poolSize (lengthScale k) k ≤ 2 ^ ((3 * (k + 1) + 7) * (k + 1)) := by
    calc
      _ ≤ poolSize (lengthScale k) k + 1 := Nat.le_succ _
      _ ≤ _ := pool_le _ _
      _ ≤ (2 ^ (3 * (k + 1) + 7)) ^ (k + 1) := Nat.pow_le_pow_left (scale_le k) _
      _ = _ := (pow_mul _ _ _).symm
  have he : (3 * (k + 1) + 7) * (k + 1) + 1 ≤ 2 ^ (k + 6) := by
    calc
      _ ≤ 4 * (k + 4) ^ 2 := by nlinarith
      _ ≤ 4 * 2 ^ (k + 4) := Nat.mul_le_mul_left _ (sq_le k)
      _ = _ := by rw [show k + 6 = (k + 4) + 2 by omega, pow_add (2 : ℕ) (k + 4) 2]; ring
  apply max_le
  · calc
      k ≤ k + 6 := by omega
      _ ≤ 2 ^ (k + 6) := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.lt_two_pow_self.le
  · calc
      _ ≤ 2 * 2 ^ ((3 * (k + 1) + 7) * (k + 1)) := Nat.mul_le_mul_left _ hb
      _ = 2 ^ ((3 * (k + 1) + 7) * (k + 1) + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he

private lemma budget_le_of_le_threshold {n k : ℕ} (hn : n ≤ threshold k) : slowBudget n ≤ k := by
  have h := Nat.log_mono_right (b := 2) (Nat.log_mono_right (b := 2) (hn.trans (threshold_upper k)))
  simp only [Nat.log_pow (by decide : 1 < 2)] at h
  unfold slowBudget
  omega

/-- This budget allows only graphs of chromatic number at most four. -/
theorem fourColorable (G : SimpleGraph V) (h : LocalCut G slowBudget) : G.Colorable 4 := by
  have block (k : ℕ) := blocksFromCuts (G := G) k (by
    intro s hs
    obtain ⟨d, hd, c, hc⟩ := h s
    exact ⟨d, hd.trans (budget_le_of_le_threshold hs), c, hc⟩)
  choose D hd he using block
  exact directFour G D hd he

end Erdos74Obstruction
