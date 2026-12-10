import Submission.EGJoinWord

/-!
# Spending one connector

The router sees only already-spent connector edges. At a vertex outside
`P`, a new connector can contribute only its first or last spoke, charged
to that occurrence of the corresponding terminal. `Fits` keeps the still
unspent part of each allowance on the left of the inequality, so each
request can transfer its charge from reserved to spent.
-/

namespace EG.Join

/-- Every endpoint of a chain edge occurs in the vertex word. -/
theorem chain_vertices (l : List ℕ) : ∀ e ∈ chainEdges l, ∀ x ∈ e, x ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih b e he x hx)

private theorem chain_nodup {l : List ℕ} (hn : l.Nodup) : (chainEdges l).Nodup := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun he => ha (chain_vertices _ _ he a (Sym2.mem_mk_left ..)), ih b ht⟩

private theorem chain_length (x : ℕ) (t : List ℕ) : (chainEdges (x :: t)).length = t.length := by
  induction t generalizing x with
  | nil => rfl
  | cons b t ih => simp only [chainEdges, List.length_cons, ih]

private theorem chain_snoc (m : List ℕ) (y : ℕ) (hne : m ≠ []) :
    chainEdges (m ++ [y]) = chainEdges m ++ [s(m.getLast hne,y)] := by
  induction m using List.twoStepInduction with
  | nil => contradiction
  | singleton v => rfl
  | cons_cons a b t _ ih => exact congrArg (List.cons s(a,b)) (ih b (List.cons_ne_nil b t))

/-- Removing the first and last spokes leaves only edges internal to `m`. -/
private theorem spokes (x y : ℕ) (m : List ℕ) (hne : m ≠ []) :
    chainEdges (x :: (m ++ [y])) = s(x,m.head hne) :: (chainEdges m ++ [s(m.getLast hne,y)]) := by
  cases m with
  | nil => contradiction
  | cons a t => exact congrArg (List.cons s(x,a)) (chain_snoc _ y hne)

private theorem external_spoke {P : Finset ℕ} {x y t v : ℕ} {m : List ℕ} (hne : m ≠ [])
    (hin : ∀ a ∈ m, a ∈ P) (ht : t ∉ P) (he : s(t,v) ∈ chainEdges (x :: (m ++ [y]))) :
    (t = x ∧ v = m.head hne) ∨ (t = y ∧ v = m.getLast hne) := by
  rw [spokes x y m hne] at he
  rcases List.mem_cons.mp he with he | he
  · rcases Sym2.eq_iff.mp he with h | h
    · exact Or.inl h
    · exact (ht (h.1 ▸ hin _ (List.head_mem hne))).elim
  · rcases List.mem_append.mp he with he | he
    · exact (ht (hin _ (chain_vertices m _ he t (Sym2.mem_mk_left ..)))).elim
    · rcases Sym2.eq_iff.mp (List.mem_singleton.mp he) with h | h
      · exact (ht (h.1 ▸ hin _ (List.getLast_mem hne))).elim
      · exact Or.inr h

private theorem spoke_charge {P : Finset ℕ} {C : Edges} {x y : ℕ} {m : List ℕ}
    (hne : m ≠ []) (hin : ∀ a ∈ m, a ∈ P)
    (hC : ∀ e ∈ C, e ∈ chainEdges (x :: (m ++ [y]))) (t : ℕ) (ht : t ∉ P) :
    (neigh C t P).card ≤ (({x} + {y} : Multiset ℕ).count t) := by
  classical
  let A : Finset ℕ := if t = x then {m.head hne} else ∅
  let B : Finset ℕ := if t = y then {m.getLast hne} else ∅
  have hsub : neigh C t P ⊆ A ∪ B := by
    intro v hv
    rcases external_spoke hne hin ht (hC _ (Finset.mem_filter.mp hv).2) with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact Finset.mem_union_left _ (by simp [A, hx])
    · exact Finset.mem_union_right _ (by simp [B, hy])
  calc
    _ ≤ A.card + B.card := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    _ = _ := by simp only [A, B, apply_ite Finset.card, Finset.card_empty, Finset.card_singleton,
                  Multiset.count_add, Multiset.count_singleton]

private theorem neigh_union_le (F C : Edges) (x : ℕ) (P : Finset ℕ) :
    (neigh (F ∪ C) x P).card ≤ (neigh F x P).card + (neigh C x P).card := by
  have h : neigh (F ∪ C) x P = neigh F x P ∪ neigh C x P := by
    ext v; simp [neigh, and_or_left]
  exact h ▸ Finset.card_union_le ..

/-- Globally spent edges are in the graph and each touches the reservoir. -/
structure Stock (E : Edges) (P : Finset ℕ) (F : Edges) : Prop where
  sub : F ⊆ E
  incident : ∀ x y, s(x,y) ∈ F → x ∈ P ∨ y ∈ P

/-- `k` requests and the terminal multiset `d` still have to be served. -/
structure Fits (n q : ℕ) (P : Finset ℕ) (F : Edges) (k : ℕ) (d : Multiset ℕ) : Prop where
  size : F.card + k * (20*q^2 + 1) ≤ n^2 / q^4
  load : ∀ t ∉ P, (neigh F t P).card + d.count t ≤ n / (100*q)

/-- An elementary scaled floor estimate. All divisions here are natural-number divisions. -/
private theorem scale_floor (n d k c b : ℕ) (hb : 0 < b) (h : k*c*b ≤ d) :
    k*(n/d)*c ≤ n/b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    _ = n/d * (k*c*b) := by ring
    _ ≤ n/d * d := Nat.mul_le_mul_left _ h
    _ ≤ n := Nat.div_mul_le_self ..

theorem size_allowance {n q k : ℕ} (hq : 10^6 ≤ q) (hk : k ≤ 2*(n^2 / q^24)) :
    k * (20*q^2 + 1) ≤ n^2 / q^4 := by
  have hpos : 0 < q := by omega
  have hq2 : 0 < q^2 := Nat.pow_pos hpos
  apply (Nat.mul_le_mul_right _ hk).trans (scale_floor _ _ _ _ _ (by positivity) ?_)
  calc
    2*(20*q^2 + 1)*q^4 ≤ (42*q^2)*q^4 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (q*q^2)*q^4 := by gcongr; omega
    _ = q^7 := by ring
    _ ≤ q^24 := Nat.pow_le_pow_right hpos (by decide)

theorem width_allowance {n q w : ℕ} (hq : 10^6 ≤ q) (hw : w ≤ n / q^8) :
    w * (20*q^2) ≤ n / (10*q) := by
  have hpos : 0 < q := by omega
  apply (Nat.mul_le_mul_right _ hw).trans
  simpa only [one_mul] using scale_floor n (q^8) 1 (20*q^2) (10*q) (by positivity) (by
    calc
      _ = 200*q^3 := by ring
      _ ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
      _ = q^4 := by ring
      _ ≤ q^8 := Nat.pow_le_pow_right hpos (by decide))

theorem load_allowance {n q : ℕ} (hq : 10^6 ≤ q) : 2*(n / (1000*q)) ≤ n / (100*q) := by
  have hpos : 0 < q := by omega
  simpa only [mul_one] using scale_floor n (1000*q) 2 1 (100*q) (by positivity) (by omega)

/-- Serve one request, reserving enough capacity for all the others. `Z` is
local to this batch; `F` and the terminal loads persist across batches. -/
theorem route_step {V P W : Finset ℕ} {E F : Edges} {q x y j k : ℕ} {d : Multiset ℕ} {Z : Finset ℕ}
    (hr : Router V E P W q) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) (hxP : x ∉ P) (hyP : y ∉ P)
    (hs : Stock E P F) (hf : Fits V.card q P F (k+1) (({x} + {y}) + d))
    (hz : Z.card + (j+1)*(20*q^2) ≤ V.card / (10*q)) :
    ∃ (m : List ℕ) (G : Edges), m ≠ [] ∧ m.Nodup ∧ (∀ a ∈ m, a ∈ P \ Z) ∧
      G.val = F.val + ↑(chainEdges (x :: (m ++ [y]))) ∧ Stock E P G ∧ Fits V.card q P G k d ∧
      (Z ∪ m.toFinset).card + j*(20*q^2) ≤ V.card / (10*q) := by
  classical
  obtain ⟨m, hne, hnd, hm, hlen, hed⟩ := hr x hx y hy hxy F Z
    (Nat.le_of_add_right_le hf.size) (Nat.le_of_add_right_le hz)
    (Nat.le_of_add_right_le (hf.load _ hxP)) (Nat.le_of_add_right_le (hf.load _ hyP))
  have hin (a) (ha : a ∈ m) : a ∈ P := (Finset.mem_sdiff.mp (hm a ha)).1
  have nx : x ∉ m := fun h => hxP (hin _ h)
  have ny : y ∉ m := fun h => hyP (hin _ h)
  have hn : (x :: (m ++ [y])).Nodup := List.nodup_cons.mpr ⟨by simp [nx, hxy],
    hnd.append (by simp) (fun a ha hb => ny (List.mem_singleton.mp hb ▸ ha))⟩
  let C : Edges := ⟨↑(chainEdges (x :: (m ++ [y]))), chain_nodup hn⟩
  have hC (e) (h : e ∈ C) : e ∈ chainEdges (x :: (m ++ [y])) := h
  have hdiff (e) (h : e ∈ C) := Finset.mem_sdiff.mp (hed e (hC _ h))
  have hd : Disjoint F C := Finset.disjoint_left.mpr fun _ he hc => (hdiff _ hc).2 he
  have hsize : C.card ≤ 20*q^2 + 1 := by
    change (chainEdges (x :: (m ++ [y]))).length ≤ _
    simpa [chain_length] using Nat.add_le_add_right hlen 1
  refine ⟨m, F ∪ C, hne, hnd, hm, ?_, ⟨Finset.union_subset hs.sub (fun _ he => (hdiff _ he).1), ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · rw [← Finset.disjUnion_eq_union F C hd]; rfl
  · intro a b h
    rcases Finset.mem_union.mp h with he | he
    · exact hs.incident a b he
    · by_cases ha : a ∈ P
      · exact Or.inl ha
      · rcases external_spoke hne hin ha (hC _ he) with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (hin _ (List.head_mem hne))
        · exact Or.inr (hin _ (List.getLast_mem hne))
  · have hb := hf.size
    rw [Nat.succ_mul] at hb
    have hu := Finset.card_union_le F C
    omega
  · intro t ht
    have hb := hf.load t ht
    rw [Multiset.count_add] at hb
    have hu := neigh_union_le F C t P
    have hc := spoke_charge hne hin hC t ht
    omega
  · rw [Nat.succ_mul] at hz
    have hu := Finset.card_union_le Z m.toFinset
    have hc := m.toFinset_card_le
    omega

end EG.Join
