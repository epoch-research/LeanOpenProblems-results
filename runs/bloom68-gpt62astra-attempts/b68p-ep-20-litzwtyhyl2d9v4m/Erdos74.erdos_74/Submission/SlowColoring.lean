import FormalConjecturesUtil

/-!
# A slowly divergent local bipartization bound forcing four-colorability

At scale `i`, failure of `i` edges to hit all sufficiently short odd walks has a
bounded finite witness (`small_witness`). Choose `slow` to be at most `i` on all
sizes up to the witness bound. A graph satisfying `Local G slow` must then admit
an edge set `E i` of size at most `i` killing all these walks (`clean_at_scale`).

Starting from the empty set, grow a region by taking its closed neighborhood and
including the endpoints of the next edge set. Each new layer lies in a controlled
union of balls in the graph with the preceding edge set deleted. The absence of
short odd walks makes that union bipartite. The deleted edges have both endpoints
in the old region, so the layer is bipartite even in the original graph. Two
alternating palettes for the layers give the four-coloring (`local_four`).
-/

namespace Erdos74.SlowColoring

open Filter SimpleGraph

/- Bounded witnesses for failure of a hitting set -/

def witnessCost (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * witnessCost L k

/-- No set of at most `k` elements intersects every member of the family `P`. -/

def Hard {α : Type*} (P : Finset α → Prop) (k : ℕ) : Prop :=
  ∀ T : Finset α, T.card ≤ k → ∃ A : Finset α, P A ∧ Disjoint A T

/-- To certify `Hard P (k + 1)`, take one member `A`. For each `e ∈ A`, append a
certificate for the subfamily avoiding `e`, now with budget `k`. -/

lemma small_witness {α : Type*} (L k : ℕ) (P : Finset α → Prop)
    (hsize : ∀ A, P A → A.card ≤ L) (h : Hard P k) :
    ∃ D : Finset α, D.card ≤ witnessCost L k ∧ Hard (fun A => P A ∧ A ⊆ D) k := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨A, hA, _⟩ := h ∅ (by simp)
    refine ⟨A, hsize A hA, fun T hT => ⟨A, ⟨hA, Finset.Subset.rfl⟩, ?_⟩⟩
    simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hT)]
  | succ k ih =>
    obtain ⟨A, hA, _⟩ := h ∅ (by simp)
    have hsub (e : α) : Hard (fun s => P s ∧ e ∉ s) k := by
      intro T hT
      obtain ⟨B, hB, hd⟩ := h (insert e T) ((Finset.card_insert_le _ _).trans (by omega))
      exact ⟨B, ⟨hB, fun he => Finset.disjoint_left.mp hd he (Finset.mem_insert_self ..)⟩,
        hd.mono_right (Finset.subset_insert ..)⟩
    choose C hC hres using fun e => ih (fun s => P s ∧ e ∉ s) (fun s hs => hsize s hs.1) (hsub e)
    refine ⟨A ∪ A.biUnion C, ?_, ?_⟩
    · calc
        _ ≤ A.card + (A.biUnion C).card := Finset.card_union_le ..
        _ ≤ A.card + ∑ e ∈ A, (C e).card := Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ A.card + ∑ _e ∈ A, witnessCost L k := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hC i)) _
        _ = A.card + A.card * witnessCost L k := by simp
        _ ≤ witnessCost L (k + 1) := Nat.add_le_add (hsize _ hA) (Nat.mul_le_mul_right _ (hsize _ hA))
    · intro T hT
      by_cases hd : Disjoint A T
      · exact ⟨A, ⟨hA, Finset.subset_union_left⟩, hd⟩
      obtain ⟨e, heA, heT⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨B, ⟨⟨hB, hne⟩, hBC⟩, hd⟩ := hres e (T.erase e) (by rw [Finset.card_erase_of_mem heT]; omega)
      refine ⟨B, ⟨hB, hBC.trans ((Finset.subset_biUnion_of_mem C heA).trans Finset.subset_union_right)⟩, ?_⟩
      exact Finset.disjoint_left.mpr (fun {x} hxB hxT =>
        Finset.disjoint_left.mp hd hxB (Finset.mem_erase.mpr ⟨fun he => hne (he ▸ hxB), hxT⟩))

/-- Bound on the total number of endpoints of `E 0, …, E i`. -/

def budget : ℕ → ℕ
  | 0 => 0
  | i + 1 => budget i + 2 * (i + 1)

def cutoff (i : ℕ) : ℕ := 3 ^ (budget (i + 1)) * (2 * (i + 1) + 1)

def threshold (i : ℕ) : ℕ := 2 * witnessCost (cutoff i) i

lemma self_le_cutoff (i : ℕ) : i ≤ cutoff i := by
  unfold cutoff
  have h : 0 < 3 ^ budget (i + 1) := by positivity
  nlinarith

lemma cost_ge (L k : ℕ) : L ≤ witnessCost L k := by cases k <;> simp [witnessCost]

lemma self_le_threshold (i : ℕ) : i ≤ threshold i := by
  have := self_le_cutoff i
  have := cost_ge (cutoff i) i
  unfold threshold
  omega

/-- The least scale whose witness-size bound reaches `n`. -/
noncomputable def slow (n : ℕ) : ℕ :=
  Nat.find (show ∃ i, n ≤ threshold i from ⟨n, self_le_threshold n⟩)

lemma slow_le {n i : ℕ} (h : n ≤ threshold i) : slow n ≤ i := Nat.find_min' _ h

lemma slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop_atTop.mpr (fun k => ⟨(∑ i ∈ Finset.range k, threshold i) + 1, fun n hn => ?_⟩)
  by_contra! h
  have h1 : n ≤ threshold (slow n) := by
    unfold slow
    exact Nat.find_spec (p := fun i => n ≤ threshold i) _
  have h2 : threshold (slow n) ≤ ∑ i ∈ Finset.range k, threshold i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (threshold i)) (Finset.mem_range.mpr h)
  omega

universe u
variable {V : Type u} {G : SimpleGraph V}

open Classical in
noncomputable def ends (D : Finset (Sym2 V)) : Finset V := D.biUnion Sym2.toFinset

lemma card_ends (D : Finset (Sym2 V)) : (ends D).card ≤ 2 * D.card := by
  classical
  calc
    _ ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := Finset.sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> omega
    _ = _ := by simp [Nat.mul_comm]

lemma ends_left {D : Finset (Sym2 V)} {v w : V} (h : s(v, w) ∈ D) : v ∈ ends D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), h, by simp⟩

lemma ends_right {D : Finset (Sym2 V)} {v w : V} (h : s(v, w) ∈ D) : w ∈ ends D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), h, by simp⟩

/-- Each finite vertex set admits a two-coloring proper off a small set of edges. -/

def Local (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ s : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f s.card ∧ ∃ c : V → Fin 2,
    ∀ {u v : V}, u ∈ s → v ∈ s → G.Adj u v → s(u, v) ∉ E → c u ≠ c v

/- Two-coloring a union of balls in the absence of short odd closed walks -/

/-- All closed walks up to length `L` are even. -/

def Clean (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ {v : V} (p : G.Walk v v), p.length ≤ L → p.length % 2 = 0

def ProperOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ {u v}, u ∈ S → v ∈ S → G.Adj u v → c u ≠ c v

def Ball (G : SimpleGraph V) (r : ℕ) (c v : V) := ∃ p : G.Walk c v, p.length ≤ r

def Around (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V := {v | ∃ c ∈ S, Ball G r c v}

lemma ball_proper {r L : ℕ} (hL : 2 * r + 1 ≤ L) (hg : Clean G L) (a : V) : ProperOn G {v | Ball G r a v} := by
  classical
  let c (v : V) : Fin 2 := if h : Ball G r a v then ⟨h.choose.length % 2, by omega⟩ else 0
  refine ⟨c, ?_⟩
  intro u v (hu : Ball G r a u) (hv : Ball G r a v) e heq
  have he := congrArg Fin.val heq
  simp only [c, dif_pos hu, dif_pos hv] at he
  have ht := hg ((hu.choose.concat e).append hv.choose.reverse) (by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have := hu.choose_spec
    have := hv.choose_spec
    omega)
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse] at ht
  omega

/-- A union of `m` balls is bipartite if the ambient graph has no sufficiently short odd closed walk. -/

lemma around_proper (S : Finset V) (r L : ℕ) (hL : 3 ^ S.card * (2 * r + 1) ≤ L)
    (hg : Clean G L) : ProperOn G (Around G S r) := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty => exact ⟨fun _ => 0, fun {u v} ⟨a, ha, _⟩ => by simp at ha⟩
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ] at hL
    have hT : 0 < 3 ^ T.card := by positivity
    by_cases hnear : ∃ b ∈ T, Ball G (2 * r + 1) b a
    · obtain ⟨b, hb, p, hp⟩ := hnear
      obtain ⟨c, hc⟩ := ih (3 * r + 1) (by nlinarith only [hL])
      have incl : Around G (insert a T) r ⊆ Around G T (3 * r + 1) := by
        rintro u ⟨z, hz, q, hq⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨b, hb, p.append q, by simp; omega⟩
        · exact ⟨z, hz, q, by omega⟩
      exact ⟨c, fun hu hv e => hc (incl hu) (incl hv) e⟩
    · have hr : 2 * r + 1 ≤ L := by
        nlinarith [Nat.mul_le_mul_right (2 * r + 1) (show 1 ≤ 3 ^ T.card * 3 by omega)]
      obtain ⟨c₁, hc₁⟩ := ball_proper hr hg a
      obtain ⟨c₂, hc₂⟩ := ih r (by nlinarith only [hL, Nat.zero_le (3 ^ T.card * (2 * r + 1))])
      have rest {u} (hu : u ∈ Around G (insert a T) r) (h : ¬Ball G r a u) : u ∈ Around G T r := by
        obtain ⟨b, hb, p⟩ := hu
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact False.elim (h p)
        · exact ⟨b, hb, p⟩
      have apart {u v} (hu : Ball G r a u) (hv : v ∈ Around G T r) (he : G.Adj u v) : False := by
        obtain ⟨p, hp⟩ := hu; obtain ⟨b, hb, q, hq⟩ := hv
        exact hnear ⟨b, hb,(q.concat he.symm).append p.reverse, by simp; omega⟩
      refine ⟨(fun u => if Ball G r a u then c₁ u else c₂ u), ?_⟩
      intro u v hu hv e
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact hc₁ h₁ h₂ e
      · exact False.elim (apart h₁ (rest hv h₂) e)
      · exact False.elim (apart h₂ (rest hu h₁) e.symm)
      · exact hc₂ (rest hu h₁) (rest hv h₂) e

/- Hitting all short odd closed walks -/

open Classical in

def WalkFamily (G : SimpleGraph V) (L : ℕ) (A : Finset (Sym2 V)) : Prop :=
  ∃ (a : V) (p : G.Walk a a), p.length ≤ L ∧ p.length % 2 ≠ 0 ∧ p.edges.toFinset = A

lemma walk_parity (c : V → Fin 2) {u v : V} (p : G.Walk u v)
    (h : ∀ {a b : V}, s(a, b) ∈ p.edges → c a ≠ c b) :
    ((c u).val + p.length) % 2 = (c v).val := by
  induction p with
  | nil => simpa using (Nat.mod_eq_of_lt (c _).isLt)
  | @cons u w v e p ih =>
    have h' := ih (fun {a b} hE => h (by simpa only [Walk.edges_cons, List.mem_cons] using Or.inr hE))
    have hh := h (a := u) (b := w) (by simp)
    have hne : (c u).val ≠ (c w).val := fun heq => hh (Fin.ext heq)
    have := (c u).isLt; have := (c w).isLt
    simp only [Walk.length_cons]; omega

/-- At each scale `k`, deleting at most `k` edges suffices to kill all short odd walks.
Otherwise, take a bounded witness `D` and apply the local coloring on `ends D`. -/

lemma clean_at_scale (h : Local G slow) (k : ℕ) :
    ∃ T : Finset (Sym2 V), T.card ≤ k ∧ Clean (G.deleteEdges ↑T) (cutoff k) := by
  classical
  by_contra hn
  have hhard : Hard (WalkFamily G (cutoff k)) k := by
    intro T hT
    have hbad : ¬ Clean (G.deleteEdges ↑T) (cutoff k) := fun hb => hn ⟨T, hT, hb⟩
    unfold Clean at hbad; push Not at hbad
    obtain ⟨v, p, hp, ho⟩ := hbad
    refine ⟨p.edges.toFinset, ⟨v, p.mapLe (G.deleteEdges_le _), by simpa using hp, by simpa using ho, by simp⟩, ?_⟩
    refine Finset.disjoint_left.mpr ?_
    intro e he ht
    induction e using Sym2.ind with
    | h a b => exact (deleteEdges_adj.mp (p.adj_of_mem_edges (List.mem_toFinset.mp he))).2 ht
  have hsize (A) (hx : WalkFamily G (cutoff k) A) : A.card ≤ cutoff k := by
    obtain ⟨v, p, hp, _, rfl⟩ := hx
    exact p.edges.toFinset_card_le.trans (by rwa [Walk.length_edges])
  obtain ⟨D, hD, hWitness⟩ := small_witness (cutoff k) k _ hsize hhard
  obtain ⟨F, hF, c, hc⟩ := h (ends D)
  have hfk : F.card ≤ k := hF.trans (slow_le ((card_ends D).trans (Nat.mul_le_mul_left 2 hD)))
  obtain ⟨A, ⟨⟨v, p, hp, ho, rfl⟩, hA⟩, hd⟩ := hWitness F hfk
  have hpar := walk_parity c p (fun {a b} he => by
    have he' := List.mem_toFinset.mpr he
    exact hc (ends_left (hA he')) (ends_right (hA he')) (p.adj_of_mem_edges he) (Finset.disjoint_left.mp hd he'))
  have := (c v).isLt; omega

/- Growing layers around the endpoints of the hitting sets -/

open Classical in
noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V
  | 0 => ends (E 0)
  | i + 1 => centers E i ∪ ends (E (i + 1))

def grown (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) : ℕ → Set V
  | 0 => (ends (E 0) : Set V)
  | i + 1 => {v | v ∈ grown G E i ∨ (∃ u ∈ grown G E i, G.Adj u v) ∨ v ∈ ends (E (i + 1))}

lemma ends_sub_centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) : ends (E i) ⊆ centers E i := by
  classical
  cases i with | zero => exact Finset.Subset.rfl | succ i => exact Finset.subset_union_right

lemma ends_sub_grown (E : ℕ → Finset (Sym2 V)) (i : ℕ) : (↑(ends (E i)) : Set V) ⊆ grown G E i := by
  cases i with | zero => exact .rfl | succ i => exact fun _ hx => Or.inr (Or.inr hx)

lemma size_centers (E : ℕ → Finset (Sym2 V)) (h : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ budget i := by
  classical
  induction i with
  | zero => exact (card_ends _).trans (show 2 * (E 0).card ≤ 0 from by have := h 0; omega)
  | succ i ih =>
    exact (Finset.card_union_le ..).trans
      (Nat.add_le_add ih ((card_ends _).trans (Nat.mul_le_mul_left 2 (h _))))

/-- A step across a deleted edge can start a fresh walk of length zero, since its far
endpoint is already one of the centers. -/

lemma grown_around (E : ℕ → Finset (Sym2 V)) (T : Finset (Sym2 V)) (C : Finset V)
    (hT : ends T ⊆ C) (i : ℕ) (hC : centers E i ⊆ C) :
    grown G E i ⊆ Around (G.deleteEdges ↑T) C i := by
  classical
  have hin {v : V} (i : ℕ) (hv : v ∈ C) : v ∈ Around (G.deleteEdges ↑T) C i :=
    ⟨v, hv, .nil, Nat.zero_le _⟩
  induction i with
  | zero => exact fun _ hv => hin _ (hC hv)
  | succ i ih =>
    have hpre := ih (Finset.subset_union_left.trans hC)
    intro v hv
    rcases hv with hv | ⟨u, hu, e⟩ | hv
    · obtain ⟨z, hz, p, hp⟩ := hpre hv; exact ⟨z, hz, p, by omega⟩
    · by_cases had : s(u, v) ∈ T
      · exact hin _ (hT (ends_right had))
      · obtain ⟨z, hz, p, hp⟩ := hpre hu
        exact ⟨z, hz, p.concat (deleteEdges_adj.mpr ⟨e, had⟩), by simp; omega⟩
    · exact hin _ (hC (Finset.mem_union_right _ hv))

lemma grown_layer (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i)
    (hG : ∀ i, Clean (G.deleteEdges ↑(E i)) (cutoff i)) (i : ℕ) :
    ProperOn G (grown G E (i + 1) \ grown G E i) := by
  classical
  let C := centers E (i + 1)
  have hL : 3 ^ C.card * (2 * (i + 1) + 1) ≤ cutoff i := by
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by omega) (size_centers E hE (i + 1))
  obtain ⟨c, hc⟩ := around_proper C (i + 1) (cutoff i) hL (hG i)
  have hCov := grown_around (G := G) E (E i) C
    ((ends_sub_centers E i).trans Finset.subset_union_left) (i + 1) (by rfl)
  refine ⟨c, fun {u v} hu hv e => hc (hCov hu.1) (hCov hv.1) (deleteEdges_adj.mpr ⟨e, ?_⟩)⟩
  exact fun he => hu.2 (ends_sub_grown E i (ends_left he))

/-- Treat a finite set as a union of radius-zero balls at a sufficiently late scale. -/

lemma finite_tail (E : ℕ → Finset (Sym2 V)) (hG : ∀ i, Clean (G.deleteEdges ↑(E i)) (cutoff i))
    (s : Finset V) : ProperOn G ((s : Set V) \ grown G E (3 ^ s.card)) := by
  let m := 3 ^ s.card
  obtain ⟨c, hc⟩ := around_proper s 0 (cutoff m) (by simpa [m] using self_le_cutoff m) (hG m)
  have hCov {u : V} (h : u ∈ s) : u ∈ Around (G.deleteEdges ↑(E m)) s 0 := ⟨u, h, .nil, le_rfl⟩
  refine ⟨c, fun {u v} hu hv e => hc (hCov hu.1) (hCov hv.1) (deleteEdges_adj.mpr ⟨e, ?_⟩)⟩
  exact fun he => hu.2 (ends_sub_grown E m (ends_left he))

/- Four-coloring by alternating palettes -/

lemma glue (A : ℕ → Set V) (h0 : A 0 = ∅)
    (hs : ∀ i ⦃u v⦄, u ∈ A i → G.Adj u v → v ∈ A (i + 1))
    (hL : ∀ i, ProperOn G (A (i + 1) \ A i)) (m : ℕ) (S : Set V) (hTail : ProperOn G (S \ A m)) :
    ∃ col : V → Fin 4, ∀ {u v}, u ∈ S → v ∈ S → G.Adj u v → col u ≠ col v := by
  classical
  let P (v : V) (i : ℕ) : Prop := v ∈ A (i + 1) ∨ m ≤ i
  have hex (v : V) : ∃ i, P v i := ⟨m, Or.inr le_rfl⟩
  let t (v : V) := Nat.find (hex v)
  have hspec (v : V) : P v (t v) := Nat.find_spec (hex v)
  have hmin {v : V} {i : ℕ} (h : P v i) : t v ≤ i := Nat.find_min' _ h
  have hle (v : V) : t v ≤ m := hmin (Or.inr le_rfl)
  have hnot (v : V) : v ∉ A (t v) := by
    intro hv
    cases ht : t v with
    | zero => simp [ht, h0] at hv
    | succ k => have := hmin (i := k) (Or.inl (ht ▸ hv)); omega
  have hmem (v : V) (h : t v < m) : v ∈ A (t v + 1) := (hspec v).resolve_right (by omega)
  have hstep {u v : V} (e : G.Adj u v) : t v ≤ t u + 1 := by
    by_cases h : t u < m
    · exact hmin (Or.inl (hs _ (hmem u h) e))
    · have := hle v; omega
  choose c hc using hL
  obtain ⟨d, hd⟩ := hTail
  let col (v : V) : Fin 2 := if t v < m then c (t v) v else d v
  refine ⟨fun v => ⟨2 * (t v % 2) + (col v).val, by have := (col v).isLt; omega⟩, ?_⟩
  intro u v hu hv e he
  have h1 := hstep e; have h2 := hstep e.symm
  have hval := congrArg Fin.val he
  change 2 * (t u % 2) + (col u).val = 2 * (t v % 2) + (col v).val at hval
  have hcu := (col u).isLt; have hcv := (col v).isLt
  have ht : t u = t v := by omega
  have heq : col u = col v := Fin.ext (by omega)
  by_cases hm : t u < m
  · have hmv : t v < m := ht ▸ hm
    have hh := hc (t u) (show u ∈ A (t u + 1) \ A (t u) from ⟨hmem _ hm, hnot _⟩)
      (show v ∈ A (t u + 1) \ A (t u) from ht ▸ ⟨hmem _ hmv, hnot _⟩) e
    exact hh (by simpa [col, hm, hmv, ← ht] using heq)
  · have hum : t u = m := by have := hle u; omega
    have hvm : t v = m := ht ▸ hum
    have htu := hnot u; have htv := hnot v
    exact hd ⟨hu, hum ▸ htu⟩ ⟨hv, hvm ▸ htv⟩ e (by simpa [col, hum, hvm] using heq)

/-- Every finite subgraph can be colored by gluing a finite sequence of layers to a
bipartite tail. Compactness then colors the whole graph. -/

lemma local_four (h : Local G slow) : G.Colorable 4 := by
  classical
  choose E hE hclean using clean_at_scale h
  have h0 : grown G E 0 = ∅ := by
    have h0 : E 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hE 0))
    simp [grown, h0, ends]
  have hs (i : ℕ) {u v : V} (hu : u ∈ grown G E i) (e : G.Adj u v) : v ∈ grown G E (i + 1) :=
    Or.inr (Or.inl ⟨u, hu, e⟩)
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro A hf
  let s := hf.toFinset
  have hcols := glue (grown G E) h0 hs (grown_layer E hE hclean) (3 ^ s.card)
    (s : Set V) (finite_tail E hclean s)
  exact Coloring.mk (fun v => hcols.choose v.1) (fun {u v} e =>
    hcols.choose_spec (hf.mem_toFinset.mpr u.2) (hf.mem_toFinset.mpr v.2) (A.adj_sub e))

end Erdos74.SlowColoring
