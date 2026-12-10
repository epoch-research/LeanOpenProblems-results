import Submission.RoutingDefs
import Submission.CloseMatchingRequests
import Submission.CloseMatchingRing
import Submission.ClosePathsBudget

/-! # Buying a matching between two fixed blocks -/

open SimpleGraph Finset

namespace EGSolve.Pool

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R B C : Finset V}
  {P : Finset (Finset V)} {D cap : ℕ}

open Classical in
/-- A nonempty even batch costs just one piece. Only its routed links are
added to the faults, not the physical edges of the matching. -/
private lemma buy_nonempty_even (route : CanRoute G R P D cap) {n : ℕ}
    (heven : (n+1) % 2 = 0) (hcap : n+1 ≤ cap) (x y : Fin (n+1) → V)
    (phys : ∀ i, G.Adj (x i) (y i)) (hB : B ∈ P) (hC : C ∈ P)
    (loc : ∀ i, x i ∈ B ∧ y i ∈ C ∧ x i ∉ R ∧ y i ∉ R)
    (sep : Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j}) :
    Buy G R D (⨆ i, edge (x i) (y i)) 1 := by
  intro F hF
  obtain ⟨s, t, adj, edges, hne, ⟨links⟩⟩ :=
    CloseMatching.route_even route hF heven hcap x y phys hB hC loc sep
  obtain ⟨v, c, hc, hgraph⟩ := CloseMatching.closed_ring (by omega) adj hne links
  let L := ⨆ i, (links.p i).toSubgraph.spanningCoe
  refine ⟨L, iSup_le (fun i => (links.p i).toSubgraph.spanningCoe_le),
    links.fresh, links.degree, links.touches, ?_⟩
  have budget : Budget c.toSubgraph.spanningCoe 1 := by
    simpa only [iSup_const] using budget_iSup_cycles (m := 1) (x := fun _ => v) (fun _ => c)
      (fun _ => hc) (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  simpa only [hgraph, edges, L] using budget

private lemma empty_budget (k : ℕ) : Budget (⊥ : SimpleGraph V) k := by
  classical
  exact ⟨∅, by simp, by simp [IsDecomposition], by simp⟩

private lemma buy_without_links {A : SimpleGraph V} {k : ℕ} (paid : Budget A k) :
    Buy G R D A k := by
  classical
  intro F _
  refine ⟨⊥, bot_le, disjoint_bot_left, ?_, fun {_ _} h => h.elim, ?_⟩
  · exact ((@maxDegree_eq_zero_iff V ⊥ _ (fun _ _ => Classical.propDecidable _)).mpr rfl).le.trans
      (Nat.zero_le 2)
  · simpa only [sup_bot_eq] using paid

/-- Restore exactly the omitted physical edge as a singleton piece. -/
private lemma budget_add_edge {A : SimpleGraph V} {k : ℕ} {u v : V} (paid : Budget A k)
    (hne : u ≠ v) (hmissing : ¬ A.Adj u v) : Budget (A ⊔ edge u v) (k+1) := by
  classical
  let E := edge u v
  have rest : Budget ((A ⊔ E) \ E) k := by
    rwa [sup_sdiff_right_self, A.sdiff_edge hmissing]
  obtain ⟨S, good, dec, hk⟩ := rest
  obtain ⟨T, good', dec', hc⟩ :=
    EG184Reduction.extend_by_edges (G := A ⊔ E) (F := E) le_sup_right good dec
  have card (inst : Fintype E.edgeSet) : (@edgeFinset _ E inst).card = 1 := by
    rw [edgeFinset, ← Set.ncard_eq_toFinset_card', edgeSet_edge_of_ne hne, Set.ncard_singleton]
  rw [card] at hc
  exact ⟨T, good', dec', hc.trans (Nat.add_le_add_right hk 1)⟩

open Classical in
/-- Leave the last matching edge unrouted and reuse the purchase for the
prefix. The omitted edge is neither in the prefix nor in the return graph. -/
private lemma buy_last {m k : ℕ} (x y : Fin (m+1) → V)
    (hne : x (Fin.last m) ≠ y (Fin.last m)) (hx : x (Fin.last m) ∉ R) (hy : y (Fin.last m) ∉ R)
    (sep : Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j})
    (prefixPaid : Buy G R D (⨆ i : Fin m, edge (x i.castSucc) (y i.castSucc)) k) :
    Buy G R D (⨆ i, edge (x i) (y i)) (k+1) := by
  intro F hF
  obtain ⟨L, hL, fresh, degree, touch, paid⟩ := prefixPaid F hF
  refine ⟨L, hL, fresh, degree, touch, ?_⟩
  let A := ⨆ i : Fin m, edge (x i.castSucc) (y i.castSucc)
  have missing : ¬ (A ⊔ L).Adj (x (Fin.last m)) (y (Fin.last m)) := by
    rintro (ha | hl)
    · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp ha
      have memi : x (Fin.last m) ∈ ({x i.castSucc, y i.castSucc} : Finset V) := by
        rcases (edge_adj ..).mp hi with ⟨he | he, _⟩ <;> rw [he.1] <;> simp
      exact Finset.disjoint_left.mp (sep i.castSucc_ne_last) memi (by simp)
    · exact (touch hl).elim hx hy
  have total : (⨆ i, edge (x i) (y i)) = A ⊔ edge (x (Fin.last m)) (y (Fin.last m)) := by
    ext u v
    simp only [A, SimpleGraph.iSup_adj, SimpleGraph.sup_adj, Fin.exists_fin_succ']
  rw [total, sup_right_comm]
  exact budget_add_edge paid hne missing

/-- A matching between the two prescribed (possibly equal) blocks can be
bought for at most two pieces: one cycle on its even prefix, and the last
edge by itself if the size is odd. -/
theorem canBuyMatching_of_canRoute (route : CanRoute G R P D cap) : CanBuyMatching G R P D cap := by
  classical
  intro m hcap x y phys ⟨B, hB, C, hC, loc⟩ sep
  cases m with
  | zero =>
    rw [iSup_of_empty]
    exact buy_without_links (empty_budget 2)
  | succ m =>
    cases m with
    | zero =>
      -- One physical edge, with no routing or cycle at all.
      apply buy_last (k := 1) x y (phys _).ne (loc _).2.2.1 (loc _).2.2.2 sep
      rw [iSup_of_empty]
      exact buy_without_links (empty_budget 1)
    | succ n =>
      by_cases heven : (n+2) % 2 = 0
      · intro F hF
        obtain ⟨L, hL, fresh, degree, touch, S, good, dec, hk⟩ :=
          buy_nonempty_even route heven hcap x y phys hB hC loc sep F hF
        exact ⟨L, hL, fresh, degree, touch, S, good, dec, hk.trans (by decide)⟩
      · apply buy_last (k := 1) x y (phys _).ne (loc _).2.2.1 (loc _).2.2.2 sep
        exact buy_nonempty_even route (by omega) (by omega) (fun i => x i.castSucc)
          (fun i => y i.castSucc) (fun i => phys i.castSucc) hB hC (fun i => loc i.castSucc)
          (fun i j hij => sep (fun he => hij (Fin.castSucc_injective _ he)))

end EGSolve.Pool
