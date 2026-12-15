import Submission.CanonicalUpper

/-!
# Sparse vertex-arrival exposure with one common reservoir

This file formalizes the finite reservoir invariant needed to simulate a
vertex-online graph game in a 3-uniform coloring. It does not formalize the
binary-trie winning strategy or claim the final improved Ramsey bound.

Only pairs requested on the arrival of the newer endpoint are exposed.
The graph may be sparse, and all restrictions use a single nested reservoir.
-/

namespace Erdos564Research.VertexOnlineFrame

open Erdos564.CanonicalUpperNew

variable {α : Type*} [DecidableEq α]

/-- `E` is the collection of exposed graph edges.  On every selected graph
triangle, at least one of its edges already controlled the triple when the
third vertex arrived.  Only fully exposed graph triangles are needed. -/
structure SparseFrame (χ : Finset α → Bool) (V U S : Finset α)
    (E : Finset (Finset α)) : Prop where
  picked_in : U ⊆ V
  available_in : S ⊆ V
  disjoint : Disjoint U S
  edge_valid : ∀ p ∈ E, p ⊆ U ∧ p.card = 2
  stable : ∀ p ∈ E, ∀ z ∈ S, ∀ w ∈ S, χ (insert z p) = χ (insert w p)
  internal : ∀ e ⊆ U, e.card = 3 →
    (∀ p ⊆ e, p.card = 2 → p ∈ E) → ∀ z ∈ S,
      ∃ p ⊆ e, p.card = 2 ∧ p ∈ E ∧ χ e = χ (insert z p)

/-- Initially there are no vertices or exposed pairs. -/
theorem sparse_empty (χ : Finset α → Bool) (V : Finset α) :
    SparseFrame χ V ∅ V ∅ := by
  refine ⟨by simp, Finset.Subset.rfl, by simp, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro e he hc
    have : e = ∅ := Finset.subset_empty.mp he
    simp [this] at hc

/-- The exposed edges added when `x` arrives, joining `x` only to `Q`. -/
def arrivalEdges (Q : Finset α) (x : α) : Finset (Finset α) :=
  Q.image (fun u => {u, x})

/-- A whole (possibly adaptively chosen) batch of incident queries can be
committed once its final nested reservoir is known.  The old graph is not
required to be complete. -/
theorem sparse_add {χ : Finset α → Bool} {V U S T Q : Finset α}
    {E : Finset (Finset α)} {x : α}
    (h : SparseFrame χ V U S E) (hx : x ∈ S) (hQ : Q ⊆ U)
    (hT : T ⊆ S.erase x)
    (hnew : ∀ u ∈ Q, ∀ z ∈ T, ∀ w ∈ T,
      χ (insert z {u, x}) = χ (insert w {u, x})) :
    SparseFrame χ V (insert x U) T (E ∪ arrivalEdges Q x) := by
  classical
  have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
  have hxU : x ∉ U := fun hxU' => (Finset.disjoint_left.mp h.disjoint hxU') hx
  have hxT : x ∉ T := fun hxT' => (Finset.mem_erase.mp (hT hxT')).1 rfl
  refine ⟨?_, hTS.trans h.available_in, ?_, ?_, ?_, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨h.available_in hx, h.picked_in⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hat
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hxT hat
    · exact (Finset.disjoint_left.mp h.disjoint ha) (hTS hat)
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hsub, hcard⟩ := h.edge_valid p hp
      exact ⟨hsub.trans (Finset.subset_insert x U), hcard⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hux : u ≠ x := fun he => hxU (he ▸ hQ hu)
      constructor
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_insert_of_mem (hQ hu)
        · have : a = x := Finset.mem_singleton.mp ha
          subst a
          exact Finset.mem_insert_self x U
      · simp [hux]
  · intro p hp z hz w hw
    rcases Finset.mem_union.mp hp with hp | hp
    · exact h.stable p hp z (hTS hz) w (hTS hw)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact hnew u hu z hz w hw
  · intro e he hecard hcomplete z hz
    by_cases hxe : x ∈ e
    · have hpU : e.erase x ⊆ U := by
        intro a ha
        have ha' := Finset.mem_erase.mp ha
        rcases Finset.mem_insert.mp (he ha'.2) with hax | haU
        · exact (ha'.1 hax).elim
        · exact haU
      have hp : (e.erase x).card = 2 := by
        have hcnt := Finset.card_erase_add_one hxe
        omega
      have hpnew := hcomplete (e.erase x) (Finset.erase_subset _ _) hp
      have hpold : e.erase x ∈ E := by
        rcases Finset.mem_union.mp hpnew with hpold | hpnew
        · exact hpold
        · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hpnew
          have hxin : x ∈ e.erase x := by rw [← heq]; simp
          exact (Finset.notMem_erase x e hxin).elim
      refine ⟨e.erase x, Finset.erase_subset _ _, hp, Finset.mem_union_left _ hpold, ?_⟩
      have hh := h.stable (e.erase x) hpold x hx z (hTS hz)
      simpa only [Finset.insert_erase hxe] using hh
    · have heU : e ⊆ U := by
        intro a ha
        rcases Finset.mem_insert.mp (he ha) with hax | haU
        · subst a
          exact (hxe ha).elim
        · exact haU
      have hcompleteOld : ∀ p ⊆ e, p.card = 2 → p ∈ E := by
        intro p hp hpcard
        rcases Finset.mem_union.mp (hcomplete p hp hpcard) with hpold | hpnew
        · exact hpold
        · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hpnew
          have hxin : x ∈ p := by rw [← heq]; simp
          exact (hxe (hp hxin)).elim
      obtain ⟨p, hp, hpcard, hpold, heq⟩ :=
        h.internal e heU hecard hcompleteOld z (hTS hz)
      exact ⟨p, hp, hpcard, Finset.mem_union_left _ hpold, heq⟩

/-- For a fixed batch, successive majority refinements pay at most one bit
per exposed edge.  The preceding theorem itself also permits adaptive batches. -/
theorem sparse_add_halving {χ : Finset α → Bool} {V U S Q : Finset α}
    {E : Finset (Finset α)} {x : α}
    (h : SparseFrame χ V U S E) (hx : x ∈ S) (hQ : Q ⊆ U) :
    ∃ T : Finset α, T ⊆ S.erase x ∧
      (S.erase x).card ≤ 2 ^ Q.card * T.card ∧
      SparseFrame χ V (insert x U) T (E ∪ arrivalEdges Q x) := by
  obtain ⟨T, hT, hcost, hstable⟩ := stable_reservoir χ x Q (S.erase x)
  exact ⟨T, hT, hcost, sparse_add h hx hQ hT hstable⟩

/-- A monochromatic clique in the exposed sparse graph extends by a common
reservoir point to a monochromatic triple clique. -/
theorem sparse_finish {χ : Finset α → Bool} {V U S B : Finset α}
    {E : Finset (Finset α)} {z : α} {b : Bool}
    (h : SparseFrame χ V U S E) (hz : z ∈ S) (hBU : B ⊆ U)
    (hmono : ∀ p ⊆ B, p.card = 2 → p ∈ E ∧ χ (insert z p) = b) :
    ∀ e ⊆ insert z B, e.card = 3 → χ e = b := by
  classical
  intro e he hecard
  by_cases hze : z ∈ e
  · have hpB : e.erase z ⊆ B := by
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      rcases Finset.mem_insert.mp (he hu'.2) with huz | huB
      · exact (hu'.1 huz).elim
      · exact huB
    have hp : (e.erase z).card = 2 := by
      have hcnt := Finset.card_erase_add_one hze
      omega
    have hh := (hmono (e.erase z) hpB hp).2
    simpa only [Finset.insert_erase hze] using hh
  · have heB : e ⊆ B := by
      intro u hu
      rcases Finset.mem_insert.mp (he hu) with huz | huB
      · subst u
        exact (hze hu).elim
      · exact huB
    have hcomplete : ∀ p ⊆ e, p.card = 2 → p ∈ E := by
      intro p hp hpcard
      exact (hmono p (hp.trans heB) hpcard).1
    obtain ⟨p, hp, hpcard, _, heq⟩ := h.internal e (heB.trans hBU) hecard hcomplete z hz
    exact heq.trans (hmono p (hp.trans heB) hpcard).2

/-- At any point in a vertex arrival, one more query can be chosen using
its previous answers.  The single new reservoir refines all previous
constraints and loses at most a factor two. -/
theorem adaptive_query (χ : Finset α → Bool) (x u : α) (Q S : Finset α)
    (hstable : ∀ v ∈ Q, ∀ z ∈ S, ∀ w ∈ S,
      χ (insert z {v, x}) = χ (insert w {v, x})) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ insert u Q, ∀ z ∈ T, ∀ w ∈ T,
        χ (insert z {v, x}) = χ (insert w {v, x}) := by
  classical
  obtain ⟨T, hTS, hcost, hnew⟩ := large_label_class S (fun z => χ (insert z {u, x}))
  refine ⟨T, hTS, hcost, ?_⟩
  intro v hv z hz w hw
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hnew z hz w hw
  · exact hstable v hv z (hTS hz) w (hTS hw)

/-- One adaptive query also returns the bit presented to the graph player. -/
theorem adaptive_query_bit (χ : Finset α → Bool) (x u : α) (Q S : Finset α)
    (hstable : ∀ v ∈ Q, ∀ z ∈ S, ∀ w ∈ S,
      χ (insert z {v, x}) = χ (insert w {v, x})) :
    ∃ T : Finset α, ∃ b : Bool, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      (∀ v ∈ insert u Q, ∀ z ∈ T, ∀ w ∈ T,
        χ (insert z {v, x}) = χ (insert w {v, x})) ∧
      (∀ z ∈ T, χ (insert z {u, x}) = b) := by
  classical
  obtain ⟨T, hTS, hcost, hnew⟩ := adaptive_query χ x u Q S hstable
  by_cases hnon : T.Nonempty
  · obtain ⟨z, hz⟩ := hnon
    refine ⟨T, χ (insert z {u, x}), hTS, hcost, hnew, ?_⟩
    intro w hw
    exact hnew u (Finset.mem_insert_self _ _) w hw z hz
  · refine ⟨T, false, hTS, hcost, hnew, ?_⟩
    intro z hz
    exact (hnon ⟨z, hz⟩).elim

/-- A transcript records the actual policy transitions, queried endpoints,
and the answer to each query. Every recorded answer is valid throughout the
final common reservoir. -/
inductive QueryTrace {σ : Type*} (χ : Finset α → Bool) (x : α)
    (choose : σ → Option α) (next : σ → Bool → σ) (T : Finset α) :
    σ → Finset α → ℕ → σ → Finset α → Prop where
  | done (st : σ) (Q : Finset α) : QueryTrace χ x choose next T st Q 0 st Q
  | step {st st' : σ} {Q Q' : Finset α} {u : α} {b : Bool} {q : ℕ}
      (hchoose : choose st = some u)
      (hbit : ∀ z ∈ T, χ (insert z {u, x}) = b)
      (hrest : QueryTrace χ x choose next T (next st b) (insert u Q) q st' Q') :
      QueryTrace χ x choose next T st Q (q + 1) st' Q'

/-- Execute an arbitrary finite-state, adaptive, vertex-arrival query policy.
At each step the policy chooses an earlier endpoint from its state; it receives
the actual retained color and can stop or change its next choice.  The result
has one nested reservoir, preserves every prior query, and costs at most one
binary factor per query.  The policy's state need not be finite; only the fuel
is finite. -/
theorem adaptive_run {σ : Type*} (χ : Finset α → Bool) (x : α) (U : Finset α)
    (choose : σ → Option α) (next : σ → Bool → σ)
    (legit : ∀ st u, choose st = some u → u ∈ U) :
    ∀ k : ℕ, ∀ (st : σ) (Q S : Finset α), Q ⊆ U →
      (∀ v ∈ Q, ∀ z ∈ S, ∀ w ∈ S,
        χ (insert z {v, x}) = χ (insert w {v, x})) →
      ∃ (Q' T : Finset α) (q : ℕ) (st' : σ), Q ⊆ Q' ∧ Q' ⊆ U ∧ T ⊆ S ∧ q ≤ k ∧
        S.card ≤ 2 ^ q * T.card ∧
        (∀ v ∈ Q', ∀ z ∈ T, ∀ w ∈ T,
          χ (insert z {v, x}) = χ (insert w {v, x})) ∧
        QueryTrace χ x choose next T st Q q st' Q' ∧
        (choose st' = none ∨ q = k) := by
  classical
  intro k
  induction k with
  | zero =>
      intro st Q S hQU hstable
      exact ⟨Q, S, 0, st, Finset.Subset.rfl, hQU, Finset.Subset.rfl,
        by omega, by simp, hstable, QueryTrace.done _ _, Or.inr rfl⟩
  | succ k ih =>
      intro st Q S hQU hstable
      cases hc : choose st with
      | none =>
          exact ⟨Q, S, 0, st, Finset.Subset.rfl, hQU, Finset.Subset.rfl,
            by omega, by simp, hstable, QueryTrace.done _ _, Or.inl hc⟩
      | some u =>
          have hu : u ∈ U := legit st u hc
          obtain ⟨A, b, hAS, hhalf, hstableA, hbit⟩ :=
            adaptive_query_bit χ x u Q S hstable
          have hQU' : insert u Q ⊆ U := Finset.insert_subset_iff.mpr ⟨hu, hQU⟩
          obtain ⟨Q', T, q, st', hQQ', hQ'U, hTA, hq, hcost, hfinal, htrace, hstop⟩ :=
            ih (next st b) (insert u Q) A hQU' hstableA
          refine ⟨Q', T, q + 1, st', ?_, hQ'U, hTA.trans hAS, by omega, ?_, hfinal, ?_, ?_⟩
          · exact (Finset.subset_insert u Q).trans hQQ'
          · calc
              S.card ≤ 2 * A.card := hhalf
              _ ≤ 2 * (2 ^ q * T.card) := Nat.mul_le_mul_left _ hcost
              _ = 2 ^ (q + 1) * T.card := by rw [pow_succ]; ring
          · exact QueryTrace.step hc (fun z hz => hbit z (hTA hz)) htrace
          · rcases hstop with hnone | hfull
            · exact Or.inl hnone
            · exact Or.inr (by omega)

/-- One complete arrival for an arbitrary adaptive policy. The final
`SparseFrame` uses the same common reservoir refined throughout that arrival. -/
theorem sparse_adaptive_arrival {σ : Type*} {χ : Finset α → Bool}
    {V U S : Finset α} {E : Finset (Finset α)} {x : α}
    (frame : SparseFrame χ V U S E) (hx : x ∈ S)
    (choose : σ → Option α) (next : σ → Bool → σ)
    (legit : ∀ st u, choose st = some u → u ∈ U)
    (fuel : ℕ) (initial : σ) :
    ∃ Q T q st', Q ⊆ U ∧ T ⊆ S.erase x ∧ q ≤ fuel ∧
      (S.erase x).card ≤ 2 ^ q * T.card ∧
      SparseFrame χ V (insert x U) T (E ∪ arrivalEdges Q x) ∧
      QueryTrace χ x choose next T initial ∅ q st' Q ∧
      (choose st' = none ∨ q = fuel) := by
  classical
  have hempty : ∀ v ∈ (∅ : Finset α), ∀ z ∈ S.erase x, ∀ w ∈ S.erase x,
      χ (insert z {v, x}) = χ (insert w {v, x}) := by simp
  obtain ⟨Q, T, q, st', _, hQU, hTS, hq, hcost, hstable, htrace, hstop⟩ :=
    adaptive_run χ x U choose next legit fuel initial ∅ (S.erase x) (by simp) hempty
  exact ⟨Q, T, q, st', hQU, hTS, hq, hcost,
    sparse_add frame hx hQU hTS hstable, htrace, hstop⟩

/-- A labeled trie branch of length `d` yields an `n`-vertex clique whenever
`d ≥ 2n-3`.  The relation `R` can simultaneously record exposedness and the
color of each queried pair.  Only ancestor/descendant pairs are assumed. -/
theorem branch_clique {d n : ℕ} (hn : 2 ≤ n) (hd : 2 * n - 3 ≤ d)
    (node : Fin (d + 1) → α) (hinj : Function.Injective node)
    (label : Fin d → Bool) (R : Finset α → Bool → Prop)
    (hpath : ∀ (i : Fin d) (j : Fin (d + 1)), i.castSucc < j →
      R {node i.castSucc, node j} (label i)) :
    ∃ B : Finset α, B.card = n ∧ ∃ b : Bool,
      ∀ p ⊆ B, p.card = 2 → R p b := by
  classical
  obtain ⟨Q, _, hQsize, hconstant⟩ :=
    large_label_class (Finset.univ : Finset (Fin d)) label
  have hQsize' : d ≤ 2 * Q.card := by simpa using hQsize
  have hroom : n - 1 ≤ Q.card := by omega
  have hQpos : 0 < Q.card := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hQpos
  obtain ⟨P, hPQ, hPcard⟩ := Finset.exists_subset_card_eq hroom
  let b := label i₀
  have hlabel : ∀ i ∈ P, label i = b := by
    intro i hi
    exact hconstant i (hPQ hi) i₀ hi₀
  let g : Fin d → α := fun i => node i.castSucc
  have hginj : Function.Injective g := by
    intro i j hij
    exact Fin.castSucc_injective d (hinj hij)
  have hlast : node (Fin.last d) ∉ P.image g := by
    intro hh
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hh
    have hidx : i.castSucc = Fin.last d := hinj heq
    have hlt := Fin.castSucc_lt_last i
    exact (lt_irrefl _ (hidx ▸ hlt)).elim
  refine ⟨insert (node (Fin.last d)) (P.image g), ?_, b, ?_⟩
  · rw [Finset.card_insert_of_notMem hlast, Finset.card_image_of_injective P hginj, hPcard]
    omega
  · intro p hp hpcard
    obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hpcard
    have ha : a ∈ insert (node (Fin.last d)) (P.image g) := hp (by simp)
    have hc : c ∈ insert (node (Fin.last d)) (P.image g) := hp (by simp)
    rcases Finset.mem_insert.mp ha with ha | ha
    · rcases Finset.mem_insert.mp hc with hc | hc
      · exact (hac (ha.trans hc.symm)).elim
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        subst a
        rw [Finset.pair_comm]
        simpa [g, hlabel j hj] using hpath j (Fin.last d) (Fin.castSucc_lt_last j)
    · rcases Finset.mem_insert.mp hc with hc | hc
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        subst c
        simpa [g, hlabel i hi] using hpath i (Fin.last d) (Fin.castSucc_lt_last i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        have hij : i ≠ j := fun heq => hac (congrArg g heq)
        rcases lt_or_gt_of_ne hij with hij | hji
        · have hij' : i.castSucc < j.castSucc := by simpa using hij
          simpa [g, hlabel i hi] using hpath i j.castSucc hij'
        · have hji' : j.castSucc < i.castSucc := by simpa using hji
          rw [Finset.pair_comm]
          simpa [g, hlabel j hj] using hpath j i.castSucc hji'

/-- The branch certificate lifts directly to a 3-uniform clique in a sparse
frame.  This remains conditional on having constructed the trie branch. -/
theorem branch_lift {χ : Finset α → Bool} {V U S : Finset α}
    {E : Finset (Finset α)} {z : α} {d n : ℕ}
    (frame : SparseFrame χ V U S E) (hz : z ∈ S)
    (hn : 2 ≤ n) (hd : 2 * n - 3 ≤ d)
    (node : Fin (d + 1) → α) (hinj : Function.Injective node)
    (hnode : ∀ i, node i ∈ U) (label : Fin d → Bool)
    (hpath : ∀ (i : Fin d) (j : Fin (d + 1)), i.castSucc < j →
      {node i.castSucc, node j} ∈ E ∧
        χ (insert z {node i.castSucc, node j}) = label i) :
    ∃ X ⊆ V, X.card = n + 1 ∧ ∃ b : Bool,
      ∀ e ⊆ X, e.card = 3 → χ e = b := by
  classical
  -- Restrict `R` so that branch_clique also records where its vertices live.
  let R : Finset α → Bool → Prop := fun p b =>
    p ⊆ U ∧ p ∈ E ∧ χ (insert z p) = b
  have hp : ∀ (i : Fin d) (j : Fin (d + 1)), i.castSucc < j →
      R {node i.castSucc, node j} (label i) := by
    intro i j hij
    refine ⟨?_, hpath i j hij⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hnode _
    · have hx' : x = node j := Finset.mem_singleton.mp hx
      subst x
      exact hnode _
  obtain ⟨B, hcard, b, hmono⟩ := branch_clique hn hd node hinj label R hp
  -- Since n ≥ 2, every vertex of B occurs in a two-element subset of B.
  have hBU : B ⊆ U := by
    intro x hx
    have hbig : 1 < B.card := by omega
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hbig x
    have hxy : x ≠ y := Ne.symm hyx
    have hsub : ({x, y} : Finset α) ⊆ B := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hx
      · have hw' : w = y := Finset.mem_singleton.mp hw
        subst w
        exact hy
    have hpc : ({x, y} : Finset α).card = 2 := by simp [hxy]
    exact (hmono {x, y} hsub hpc).1 (by simp)
  have hzU : z ∉ U := fun hzU => (Finset.disjoint_left.mp frame.disjoint hzU) hz
  have hzB : z ∉ B := fun hzB => hzU (hBU hzB)
  have hgraph : ∀ p ⊆ B, p.card = 2 → p ∈ E ∧ χ (insert z p) = b := by
    intro p hp hpc
    exact (hmono p hp hpc).2
  refine ⟨insert z B, ?_, ?_, b, sparse_finish frame hz hBU hgraph⟩
  · exact Finset.insert_subset_iff.mpr ⟨frame.available_in hz, hBU.trans frame.picked_in⟩
  · rw [Finset.card_insert_of_notMem hzB, hcard]

/-- All binary words of length strictly smaller than `d`. -/
def wordsBelow : ℕ → Finset (List Bool)
  | 0 => ∅
  | d + 1 => insert [] (((wordsBelow d).image (false :: ·)) ∪
      ((wordsBelow d).image (true :: ·)))

theorem mem_wordsBelow (w : List Bool) : ∀ d, w ∈ wordsBelow d ↔ w.length < d := by
  induction w with
  | nil =>
      intro d
      cases d with
      | zero => simp [wordsBelow]
      | succ d => simp [wordsBelow]
  | cons b w ih =>
      intro d
      cases d with
      | zero => simp [wordsBelow]
      | succ d =>
          cases b <;> simp [wordsBelow, ih]

theorem card_wordsBelow (d : ℕ) : (wordsBelow d).card + 1 = 2 ^ d := by
  classical
  induction d with
  | zero => simp [wordsBelow]
  | succ d ih =>
      let L := (wordsBelow d).image (false :: ·)
      let R := (wordsBelow d).image (true :: ·)
      have hnil : ([] : List Bool) ∉ L ∪ R := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          cases hw
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          cases hw
      have hdis : Disjoint L R := by
        apply Finset.disjoint_left.mpr
        intro w hwL hwR
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hwL
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hwR
        have hh := hu.trans hv.symm
        cases hh
      have hL : L.card = (wordsBelow d).card := by
        apply Finset.card_image_of_injective
        intro x y h
        exact List.cons.inj h |>.2
      have hR : R.card = (wordsBelow d).card := by
        apply Finset.card_image_of_injective
        intro x y h
        exact List.cons.inj h |>.2
      change (insert [] (L ∪ R)).card + 1 = 2 ^ (d + 1)
      rw [Finset.card_insert_of_notMem hnil, Finset.card_union_of_disjoint hdis, hL, hR,
        pow_succ]
      omega

/-- `2^d` different trie labels force a word of length at least `d`.
This is the occupancy count used by the online strategy. -/
theorem exists_long_word {d : ℕ} (P : Finset (List Bool))
    (hcard : 2 ^ d ≤ P.card) : ∃ w ∈ P, d ≤ w.length := by
  classical
  by_contra hn
  have hsub : P ⊆ wordsBelow d := by
    intro w hw
    apply (mem_wordsBelow w d).2
    by_contra hh
    exact hn ⟨w, hw, by omega⟩
  have hle := Finset.card_le_card hsub
  have hcount := card_wordsBelow d
  omega

/-- If only the final arrival reaches depth `d`, the query count is within
the budget used in the paper proof. -/
theorem branch_query_budget {d t v q : ℕ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (htv : t ≤ v)
    (hq : q ≤ (d - 1) * (t - 1) + d) :
    q ≤ (d - 1) * v + 1 := by
  have hd' : d - 1 + 1 = d := by omega
  have ht' : t - 1 + 1 = t := by omega
  have heq : (d - 1) * (t - 1) + d = (d - 1) * t + 1 := by
    calc
      (d - 1) * (t - 1) + d = (d - 1) * (t - 1) + (d - 1 + 1) := by rw [hd']
      _ = (d - 1) * (t - 1 + 1) + 1 := by ring
      _ = (d - 1) * t + 1 := by rw [ht']
  rw [heq] at hq
  exact hq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ htv) _)

/-- Integer form of the common-reservoir accounting invariant.  `q` is the
number of binary queries, `a` the number of deleted vertices, and `s` the
current reservoir size.  No assumption about the order of operations or
about adaptivity occurs here. -/
def Ledger (N q a s : ℕ) : Prop := N ≤ 2 ^ q * (s + a)

theorem ledger_initial (N : ℕ) : Ledger N 0 0 N := by simp [Ledger]

theorem ledger_delete {N q a s : ℕ} (h : Ledger N q a (s + 1)) :
    Ledger N q (a + 1) s := by
  simpa [Ledger, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem ledger_query {N q a s t : ℕ} (h : Ledger N q a s)
    (hhalf : s ≤ 2 * t) : Ledger N (q + 1) a t := by
  unfold Ledger at *
  calc
    N ≤ 2 ^ q * (s + a) := h
    _ ≤ 2 ^ q * (2 * (t + a)) := by
      apply Nat.mul_le_mul_left
      omega
    _ = 2 ^ (q + 1) * (t + a) := by rw [pow_succ]; ring

/-- If the run uses at most `m` queries and was funded by `(v+1)2^m`,
then its one common reservoir has at least `v+1-a` elements. -/
theorem ledger_remaining {N q a s m v : ℕ} (h : Ledger N q a s)
    (hq : q ≤ m) (hN : (v + 1) * 2 ^ m ≤ N) : v + 1 ≤ s + a := by
  have hp : 2 ^ q ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hq
  have hm : 2 ^ m * (v + 1) ≤ 2 ^ m * (s + a) := by
    calc
      2 ^ m * (v + 1) = (v + 1) * 2 ^ m := by ring
      _ ≤ N := hN
      _ ≤ 2 ^ q * (s + a) := h
      _ ≤ 2 ^ m * (s + a) := Nat.mul_le_mul_right _ hp
  exact Nat.le_of_mul_le_mul_left hm (by positivity)

/-- The advertised simplified threshold pays the exact trie budget. -/
theorem trie_raw_le_simple (d : ℕ) (hd : 1 ≤ d) :
    (2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1) ≤
      2 ^ (d * 2 ^ d + 1) := by
  have hsucc : 2 ^ d + 1 ≤ 2 ^ (2 ^ d) := by
    exact Nat.succ_le_iff.mpr (Nat.lt_two_pow_self : 2 ^ d < 2 ^ (2 ^ d))
  have heq : 2 ^ d + ((d - 1) * 2 ^ d + 1) = d * 2 ^ d + 1 := by
    have hd' : d - 1 + 1 = d := by omega
    calc
      2 ^ d + ((d - 1) * 2 ^ d + 1) = ((d - 1) + 1) * 2 ^ d + 1 := by ring
      _ = d * 2 ^ d + 1 := by rw [hd']
  calc
    (2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1) ≤
        2 ^ (2 ^ d) * 2 ^ ((d - 1) * 2 ^ d + 1) :=
      Nat.mul_le_mul_right _ hsucc
    _ = 2 ^ (2 ^ d + ((d - 1) * 2 ^ d + 1)) := (pow_add 2 _ _).symm
    _ = 2 ^ (d * 2 ^ d + 1) := by rw [heq]

/-- The simplified threshold has top exponent `d + ceil(log₂(d+1))`. -/
theorem trie_simple_le_double (d : ℕ) :
    2 ^ (d * 2 ^ d + 1) ≤ 2 ^ (2 ^ (d + Nat.clog 2 (d + 1))) := by
  apply Nat.pow_le_pow_right (by omega)
  have hp : 1 ≤ 2 ^ d := by
    have hp0 : 0 < (2 : ℕ) ^ d := by positivity
    omega
  have hc : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (by omega) _
  calc
    d * 2 ^ d + 1 ≤ (d + 1) * 2 ^ d := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (d + 1) * 2 ^ d := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (d + Nat.clog 2 (d + 1)) := by rw [pow_add]; ring

/-- The exact certificate whose construction for the trie policy remains to
be formalized. It requires an actually exposed branch on a common reservoir
for every triple coloring, not merely an edge-online strategy. -/
def BranchCertificate (N d : ℕ) : Prop :=
  ∀ χ : Finset (Fin N) → Bool,
    ∃ (U S : Finset (Fin N)) (E : Finset (Finset (Fin N))) (z : Fin N)
      (node : Fin (d + 1) → Fin N) (label : Fin d → Bool),
      SparseFrame χ Finset.univ U S E ∧ z ∈ S ∧ Function.Injective node ∧
      (∀ i, node i ∈ U) ∧
      (∀ (i : Fin d) (j : Fin (d + 1)), i.castSucc < j →
        {node i.castSucc, node j} ∈ E ∧
        χ (insert z {node i.castSucc, node j}) = label i)

/-- An exposed branch certificate yields an actual 3-uniform Ramsey bound. -/
theorem hypergraphRamsey_le_of_branch {n d N : ℕ}
    (hn : 2 ≤ n) (hd : 2 * n - 3 ≤ d) (hcert : BranchCertificate N d) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤ N := by
  have hmem : N ∈ {m | ∀ χ : Finset (Fin m) → Bool,
      ∃ X : Finset (Fin m), X.card = n + 1 ∧ ∃ b : Bool,
        ∀ e : Finset (Fin m), e ⊆ X → e.card = 3 → χ e = b} := by
    intro χ
    obtain ⟨U, S, E, z, node, label, frame, hz, hinj, hnode, hpath⟩ := hcert χ
    obtain ⟨X, _, hcard, b, hmono⟩ :=
      branch_lift frame hz hn hd node hinj hnode label hpath
    exact ⟨X, hcard, b, hmono⟩
  exact Nat.sInf_le hmem

/-- Conditional final bound: the only unproved premise is the precise
branch certificate at the stated budget. -/
theorem double_upper_of_branch_certificate {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 * n - 3 ≤ d) (hdpos : 1 ≤ d)
    (hcert : BranchCertificate ((2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1)) d) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤
      2 ^ (2 ^ (d + Nat.clog 2 (d + 1))) := by
  exact (hypergraphRamsey_le_of_branch hn hd hcert).trans
    ((trie_raw_le_simple d hdpos).trans (trie_simple_le_double d))

#print axioms sparse_add
#print axioms sparse_add_halving
#print axioms sparse_finish
#print axioms adaptive_query
#print axioms adaptive_run
#print axioms sparse_adaptive_arrival
#print axioms branch_clique
#print axioms branch_lift
#print axioms exists_long_word
#print axioms branch_query_budget
#print axioms ledger_remaining
#print axioms trie_raw_le_simple
#print axioms trie_simple_le_double
#print axioms hypergraphRamsey_le_of_branch
#print axioms double_upper_of_branch_certificate

end Erdos564Research.VertexOnlineFrame
