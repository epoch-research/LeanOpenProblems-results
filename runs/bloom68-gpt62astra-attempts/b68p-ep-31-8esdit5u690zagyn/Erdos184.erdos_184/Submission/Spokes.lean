import Submission.BankDefs

/-!
# Reserving spokes into two banks

Each request has a side, a sender outside that bank, and one of two slots.
`EG184.exists_spokes` reserves an undirected edge for every request, with a
single incoming load bound shared by the two sides. `Spokes.graph` is the
graph of reserved edges. `BoundedPathPartition.spokeSlots` assigns the ends of
a path partition to distinct requests on a given side.
-/

open Finset Filter SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

namespace SpokeIx

variable {B : Bool → Finset V}

/-- One of the two requests at this sender on this side. -/
def slot (j : SpokeIx B) : Fin 2 := j.2.2

omit [Fintype V] in
@[ext] theorem ext {a b : SpokeIx B} (hi : a.side = b.side) (hx : a.src = b.src)
    (hk : a.slot = b.slot) : a = b := by
  rcases a with ⟨i, ⟨x, hx'⟩, k⟩
  rcases b with ⟨i', ⟨x', hx''⟩, k'⟩
  cases hi; cases hx; cases hk; rfl

/-- Two slots on each of two sides, even if the banks overlap. -/
theorem card_le (B : Bool → Finset V) [Fintype (SpokeIx B)] : Fintype.card (SpokeIx B) ≤ 4 * Fintype.card V := by
  let f (a : SpokeIx B) := (a.src, a.side, a.slot)
  have hf : Function.Injective f := fun _ _ h => ext
    (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h) (congrArg (fun p => p.2.2) h)
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.reduceMul,
    Nat.mul_comm _ 4] using Fintype.card_le_of_injective f hf

omit [Fintype V] in
/-- In any partial reservation at most four requests have a given sender. -/
theorem card_filter_src_le [DecidableEq V] (t : Finset (SpokeIx B)) (x : V) :
    (t.filter fun j => j.src = x).card ≤ 4 := by
  have h : (t.filter fun j => j.src = x).card ≤ (univ : Finset (Bool × Fin 2)).card := by
    apply card_le_card_of_injOn (fun j : SpokeIx B => (j.side, j.slot)) (fun _ _ => mem_univ _)
    intro a ha b hb he
    exact ext (congrArg Prod.fst he) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      (congrArg Prod.snd he)
  simpa using h

end SpokeIx

namespace Spokes

variable {G : SimpleGraph V} {B : Bool → Finset V} {K : ℕ}

open Classical in
/-- The sets excluded by one greedy step are the full receivers, the senders
of edges already entering this sender, and the receivers it already uses. -/
private theorem fresh_port (t : Finset (SpokeIx B)) (p : SpokeIx B → V) (j : SpokeIx B)
    (hK : 0 < K) (hload : ∀ x, (t.filter fun k => p k = x).card ≤ K)
    (hd : t.card / K + K + 4 < degInto G (B j.side) j.src) :
    ∃ w, (G.Adj j.src w ∧ w ∈ B j.side) ∧ (t.filter fun k => p k = w).card < K ∧
      ∀ k ∈ t, s(k.src, p k) ≠ s(j.src, w) := by
  let sat := univ.filter fun x => K ≤ (t.filter fun k => p k = x).card
  let incoming := (t.filter fun k => p k = j.src).image SpokeIx.src
  let outgoing := (t.filter fun k => k.src = j.src).image p
  have hsat : sat.card ≤ t.card / K := (Nat.le_div_iff_mul_le hK).mpr (calc
    sat.card * K = ∑ _x ∈ sat, K := by simp
    _ ≤ ∑ x ∈ sat, (t.filter fun k => p k = x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ = (t.filter fun k => p k ∈ sat).card := sum_card_fiberwise_eq_card_filter t sat p
    _ ≤ t.card := card_filter_le ..)
  have hin : incoming.card ≤ K := card_image_le.trans (hload _)
  have hout : outgoing.card ≤ 4 := card_image_le.trans (SpokeIx.card_filter_src_le ..)
  have hbad : (sat ∪ incoming ∪ outgoing).card ≤ t.card / K + K + 4 :=
    (card_union_le ..).trans (add_le_add ((card_union_le ..).trans (add_le_add hsat hin)) hout)
  rw [degInto_eq_card_inter] at hd
  obtain ⟨w, hw, ok⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hd)
  simp only [mem_union, not_or] at ok
  refine ⟨w, ⟨(G.mem_neighborFinset ..).mp (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩,
    lt_of_not_ge (fun h => ok.1.1 (mem_filter.mpr ⟨mem_univ _, h⟩)), ?_⟩
  intro k hk he
  rcases Sym2.eq_iff.mp he with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · exact ok.2 (mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, hs⟩, hp⟩)
  · exact ok.1.2 (mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, hp⟩, hs⟩)

/-- Finite degree criterion for a greedy reservation with integral cap `K`. -/
theorem nonempty_of_capacity (G : SimpleGraph V) (n : ℕ) (B : Bool → Finset V)
    (hK : 0 < K) (hcap : (K : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ))
    (hd : ∀ i x, Nat.card (SpokeIx B) / K + K + 4 < degInto G (B i) x) :
    Nonempty (Spokes G n B) := by
  classical
  rw [Nat.card_eq_fintype_card] at hd
  have build (t : Finset (SpokeIx B)) : ∃ p : SpokeIx B → V,
      (∀ k ∈ t, G.Adj k.src (p k) ∧ p k ∈ B k.side) ∧
      Set.InjOn (fun k => s(k.src, p k)) t ∧ ∀ x, (t.filter fun k => p k = x).card ≤ K := by
    induction t using Finset.induction_on with
    | empty => exact ⟨SpokeIx.src, by simp⟩
    | @insert j t hj ih =>
      obtain ⟨p, hv, hi, hl⟩ := ih
      have ht := Nat.div_le_div_right (card_le_univ t) (c := K)
      obtain ⟨w, hw, hfree, hfresh⟩ := fresh_port t p j hK hl
        ((Nat.add_le_add_right (Nat.add_le_add_right ht K) 4).trans_lt (hd _ _))
      let q := Function.update p j w
      have newval : q j = w := Function.update_self ..
      have keep (k) (hk : k ∈ t) : q k = p k := Function.update_of_ne (ne_of_mem_of_not_mem hk hj) ..
      refine ⟨q, ?_, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · rwa [newval]
        · rw [keep k hk]; exact hv k hk
      · rw [coe_insert, Set.injOn_insert hj]
        refine ⟨hi.congr (fun k hk => by dsimp; rw [keep k hk]), ?_⟩
        rintro ⟨k, hk, he⟩
        exact hfresh k hk (by simpa only [keep k hk, newval] using he)
      · intro x
        have same : (t.filter fun k => q k = x) = t.filter fun k => p k = x :=
          filter_congr fun k hk => by rw [keep k hk]
        rw [filter_insert, same, newval]
        by_cases he : w = x
        · subst x
          rw [if_pos rfl, card_insert_of_notMem (fun h => hj (mem_filter.mp h).1)]
          exact hfree
        · simpa only [if_neg he] using hl x
  obtain ⟨p, hv, hi, hl⟩ := build univ
  exact ⟨⟨p, fun j => (hv j (mem_univ _)).1, fun j => (hv j (mem_univ _)).2,
    (by simpa only [coe_univ, Set.injOn_univ] using hi), fun v => (Nat.cast_le.mpr (hl v)).trans hcap⟩⟩

/-- The forbidden receivers occupy at most `8 n^.75 + n^.25 + 4` vertices,
even after rounding the cap down. -/
private theorem eventually_capacity : ∀ᶠ n : ℕ in atTop,
    let K := ⌊(n : ℝ) ^ (0.25 : ℝ)⌋₊
    0 < K ∧ ((4 * n / K + K + 4 : ℕ) : ℝ) < (n : ℝ) ^ (0.985 : ℝ) := by
  have grow : Tendsto (fun n : ℕ => (n : ℝ) ^ (0.235 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), grow.eventually_gt_atTop 13] with n hn hg
  let K := ⌊(n : ℝ) ^ (0.25 : ℝ)⌋₊
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : 0 < K := Nat.floor_pos.mpr (Real.one_le_rpow hn₁ (by norm_num))
  have hround : (n : ℝ) ^ (0.25 : ℝ) ≤ 2 * K := by
    have hlo : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    have hr : (n : ℝ) ^ (0.25 : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlo, hr]
  have hdiv : ((4 * n / K : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ (0.75 : ℝ) := by
    refine Nat.cast_div_le.trans ((div_le_iff₀ (Nat.cast_pos.mpr hK)).mpr ?_)
    have h := mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ (n : ℝ) ^ (0.75 : ℝ))
    rw [← Real.rpow_add hn₀, show (0.75 : ℝ) + 0.25 = 1 by norm_num, Real.rpow_one] at h
    push_cast
    linarith only [h]
  have gap : 13 * (n : ℝ) ^ (0.75 : ℝ) < (n : ℝ) ^ (0.985 : ℝ) := calc
    _ < (n : ℝ) ^ (0.235 : ℝ) * (n : ℝ) ^ (0.75 : ℝ) := mul_lt_mul_of_pos_right hg (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  refine ⟨hK, ?_⟩
  change ((4 * n / K + K + 4 : ℕ) : ℝ) < _
  push_cast
  have hKle : (K : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ) := Nat.floor_le (by positivity)
  linarith only [hdiv, hKle, gap, Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 0.75),
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (0.25 : ℝ) ≤ 0.75)]

end Spokes

/-- Uniformly for large `n` (in particular `n = card V`), reserve two edges
from each sender into each bank it is outside. No disjointness or size bound
on the banks is needed. -/
theorem exists_spokes.{u} : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V], Fintype.card V ≤ n →
    ∀ (G : SimpleGraph V) (B : Bool → Finset V),
    (∀ i x, (n : ℝ) ^ (0.985 : ℝ) ≤ (degInto G (B i) x : ℝ)) → Nonempty (Spokes G n B) := by
  classical
  apply eventually_atTop.mp
  filter_upwards [Spokes.eventually_capacity] with n budget
  intro V _ hV G B hd
  let K := ⌊(n : ℝ) ^ (0.25 : ℝ)⌋₊
  apply Spokes.nonempty_of_capacity G n B (K := K) budget.1 (Nat.floor_le (by positivity))
  intro i x
  rw [Nat.card_eq_fintype_card]
  have hc := (SpokeIx.card_le B).trans (Nat.mul_le_mul_left 4 hV)
  have h : 4 * n / K + K + 4 < degInto G (B i) x := Nat.cast_lt.mp (budget.2.trans_le (hd i x))
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_le_div_right hc) K) 4).trans_lt h

namespace Spokes

variable {G : SimpleGraph V} {n : ℕ} {B : Bool → Finset V} (S : Spokes G n B)

open Classical in
/-- One undirected edge per request, without repetitions. -/
noncomputable def reservedEdges : Finset (Sym2 V) :=
  univ.map ⟨fun j => s(j.src, S.port j), S.inj⟩

@[simp] theorem mem_reservedEdges {e : Sym2 V} :
    e ∈ S.reservedEdges ↔ ∃ j, s(j.src, S.port j) = e := by simp [reservedEdges]

@[simp] theorem card_reservedEdges [Fintype (SpokeIx B)] : S.reservedEdges.card = Fintype.card (SpokeIx B) := by
  simp only [reservedEdges, card_map, card_univ, ← Nat.card_eq_fintype_card]

theorem reservedEdges_subset : (S.reservedEdges : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨j, rfl⟩ := S.mem_reservedEdges.mp he
  exact S.adj j

/-- The spanning graph consisting of exactly the reserved edges. -/
noncomputable def graph : SimpleGraph V := fromEdgeSet S.reservedEdges

@[simp] theorem graph_edgeSet : S.graph.edgeSet = (S.reservedEdges : Set (Sym2 V)) :=
  (S.graph.edgeSet_eq_iff _).mpr ⟨rfl, Set.subset_compl_iff_disjoint_right.mp
    (S.reservedEdges_subset.trans G.edgeSet_subset_compl_diagSet)⟩

theorem graph_le : S.graph ≤ G := edgeSet_subset_edgeSet.mp (S.graph_edgeSet ▸ S.reservedEdges_subset)

theorem graph_adj (j : SpokeIx B) : S.graph.Adj j.src (S.port j) := by
  change s(j.src, S.port j) ∈ S.graph.edgeSet
  rw [S.graph_edgeSet]
  exact S.mem_reservedEdges.mpr ⟨j, rfl⟩

@[simp] theorem graph_edgeFinset [Fintype S.graph.edgeSet] : S.graph.edgeFinset = S.reservedEdges := by
  ext e; rw [mem_edgeFinset, S.graph_edgeSet]; rfl

theorem graph_card_le [Fintype S.graph.edgeSet] (hV : Fintype.card V ≤ n) :
    S.graph.edgeFinset.card ≤ 4 * n := by
  classical
  rw [S.graph_edgeFinset, S.card_reservedEdges]
  exact (SpokeIx.card_le B).trans (Nat.mul_le_mul_left 4 hV)

/-- If paid as single edges the entire reservation costs at most `4n`. -/
theorem fits_graph (hV : Fintype.card V ≤ n) : Fits S.graph (4 * (n : ℝ)) := by
  classical
  exact fits_mono (fits_singles S.graph) (by exact_mod_cast S.graph_card_le hV)

end Spokes

namespace BoundedPathPartition

variable {H G : SimpleGraph V} {B : Bool → Finset V} {i : Bool} {n : ℕ}

/-- Labels of both ends of each piece in one bank's reservation. The single
injectivity field also rules out collisions between starts and finishes of
*different* pieces. It does not require distinct ports. -/
structure SpokeSlots (D : BoundedPathPartition H) (B : Bool → Finset V) (i : Bool) where
  u : Fin D.size → SpokeIx B
  v : Fin D.size → SpokeIx B
  side_u : ∀ k, (u k).side = i
  side_v : ∀ k, (v k).side = i
  src_u : ∀ k, (u k).src = (D.piece k).src
  src_v : ∀ k, (v k).src = (D.piece k).dst
  inj : Function.Injective (Sum.elim u v)

/-- Number the at most two pieces ending at `x` in the two slots at `x`.
Distinct ends of each individual piece allow the same numbering to be used
for both roles, without preferring starts over finishes. -/
noncomputable def spokeSlots (D : BoundedPathPartition H) (B : Bool → Finset V) (i : Bool)
    (hout : ∀ k, (D.piece k).src ∉ B i ∧ (D.piece k).dst ∉ B i) : D.SpokeSlots B i := by
  classical
  let number (x : V) : ↥(D.endsAt x) ↪ Fin 2 :=
    (D.endsAt x).equivFin.toEmbedding.trans (Fin.castLEEmb (D.ends_le x))
  let assign (x : V) (hx : x ∉ B i) (e : D.endsAt x) : SpokeIx B := ⟨i, ⟨x, hx⟩, number x e⟩
  have samePiece {x y : V} {hx : x ∉ B i} {hy : y ∉ B i} {a : D.endsAt x} {b : D.endsAt y}
      (he : assign x hx a = assign y hy b) : a.val = b.val := by
    have hxy : x = y := congrArg SpokeIx.src he
    subst y
    exact congrArg Subtype.val ((number x).injective (congrArg SpokeIx.slot he))
  let u (k : Fin D.size) := assign _ (hout k).1 ⟨k, (D.mem_endsAt ..).mpr (.inl rfl)⟩
  let v (k : Fin D.size) := assign _ (hout k).2 ⟨k, (D.mem_endsAt ..).mpr (.inr rfl)⟩
  refine ⟨u, v, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Sum.elim_injective.mpr ⟨fun _ _ h => samePiece h, fun _ _ h => samePiece h, ?_⟩⟩
  intro a b h
  obtain rfl : a = b := samePiece h
  exact D.distinct_ends a (congrArg SpokeIx.src h)

/-- Edge avoidance suffices: each end of a nontrivial piece lies on an edge. -/
noncomputable def spokeSlotsOfAvoids (D : BoundedPathPartition H) (B : Bool → Finset V) (i : Bool)
    (havoid : ∀ ⦃x y⦄, H.Adj x y → x ∉ B i ∧ y ∉ B i) : D.SpokeSlots B i :=
  D.spokeSlots B i fun k => by
    have hn := Walk.not_nil_of_ne (p := (D.piece k).walk) (D.distinct_ends k)
    exact ⟨(havoid (Walk.adj_snd hn)).1, (havoid (Walk.adj_penultimate hn)).2⟩

namespace SpokeSlots

variable {D : BoundedPathPartition H} (A : D.SpokeSlots B i)

theorem distinct_senders (k : Fin D.size) : (A.u k).src ≠ (A.v k).src := by
  rw [A.src_u, A.src_v]; exact D.distinct_ends k

theorem port_mem (S : Spokes G n B) (k : Fin D.size) : S.port (A.u k) ∈ B i ∧ S.port (A.v k) ∈ B i := by
  simpa only [A.side_u, A.side_v] using And.intro (S.mem (A.u k)) (S.mem (A.v k))

theorem edge_injective (S : Spokes G n B) : Function.Injective fun e =>
    let j := Sum.elim A.u A.v e
    s(j.src, S.port j) := S.inj.comp A.inj

/-- Charge a pair using port `x` to one of its ends using `x`. Even when both
ends use `x`, this charges a distinct reserved request for each pair. -/
theorem portPair_card_le [DecidableEq V] [Fintype (SpokeIx B)] (S : Spokes G n B) (x : V) :
    (univ.filter fun k => S.port (A.u k) = x ∨ S.port (A.v k) = x).card ≤
      (univ.filter fun j => S.port j = x).card := by
  let pick (k : Fin D.size) : Fin D.size ⊕ Fin D.size :=
    if S.port (A.u k) = x then .inl k else .inr k
  have hp : Function.LeftInverse (Sum.elim id id) pick := by
    intro k; dsimp only [pick]; split <;> rfl
  apply card_le_card_of_injOn (Sum.elim A.u A.v ∘ pick) _ (A.inj.comp hp.injective).injOn
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  dsimp only [Function.comp_apply, pick]
  split
  next h => exact h
  next h => exact (mem_filter.mp hk).2.resolve_left h

/-- Numeric pair-load bound, with the caller's equality decider. -/
theorem portPair_load [d : DecidableEq V] (S : Spokes G n B) (x : V) :
    ((univ.filter fun k => S.port (A.u k) = x ∨ S.port (A.v k) = x).card : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ) := by
  -- `Spokes.load` fixes the classical equality decider.
  cases Subsingleton.elim (Classical.typeDecidableEq V) d
  classical
  exact (Nat.cast_le.mpr (A.portPair_card_le S x)).trans (S.load x)

open Classical in
/-- The same bound with the decider fixed in `RoutesBank`, so `A.routesBank_load S`
can be passed directly even when the caller has a different `DecidableEq V`. -/
theorem routesBank_load (S : Spokes G n B) (x : V) :
    ((univ.filter fun k => S.port (A.u k) = x ∨ S.port (A.v k) = x).card : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ) :=
  A.portPair_load S x

end SpokeSlots
end BoundedPathPartition
end EG184
