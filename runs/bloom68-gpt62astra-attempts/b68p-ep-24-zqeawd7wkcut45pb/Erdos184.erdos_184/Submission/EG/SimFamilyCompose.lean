import Submission.EG.SimFamilyStep

/-! # Composing simulations in disjoint cores

The forward pass shrinks the shell. The reverse pass first lifts the *whole*
partition through the tail, then feeds both the restored exterior graph and
the tail's spent supply to the first move as exterior edges. In particular
this does not require an atom of the partition to visit only one core. -/

namespace EG.SimFamily
open Cores

/-- Output on disjoint cores, with a separate vertex allowance, fee and
residual rate on each core. `liftWith` also allows unrelated exterior edges
to be specified *after* `T,J` have been chosen. -/
structure Compression (C : Finset VSet) (S : VSet) (F : Edges) (supply : VSet → Edges)
    (proxies fee left : VSet → ℝ) (T : VSet) (J : Edges) : Prop where
  sub : T ⊆ S
  graph : On T J
  edges : J.card ≤ F.card
  exterior : S \ support C ⊆ T
  ports : ∀ B ∈ C, ((T ∩ B).card : ℝ) ≤ proxies B
  free : ∀ B ∈ C, ∀ ⦃x y : ℕ⦄, s(x,y) ∈ J → x ∈ B → y ∉ B
  off : ∀ ⦃x y : ℕ⦄, x ∉ support C → y ∉ support C → (s(x,y) ∈ J ↔ s(x,y) ∈ F)
  liftWith : ∀ (X : VSet) (W : Edges), Disjoint X (support C) → On X W →
    ∀ b : ℝ, Cover (W ∪ J) b → ∃ U ⊆ C.biUnion supply,
      (∀ B ∈ C, Expands (supply B \ U) B (left B)) ∧ Cover ((W ∪ F) ∪ U) (b + ∑ B ∈ C, fee B)

variable {C R : Finset VSet} {S B P T : VSet} {F K J : Edges} {supply : VSet → Edges}
  {proxies fee left : VSet → ℝ}

/-- Total number of surviving vertices, counting the exterior only once. -/
theorem Compression.order (a : Compression C S F supply proxies fee left T J) :
    (T.card : ℝ) ≤ (S \ support C).card + ∑ B ∈ C, proxies B := by
  classical
  have sub : T ⊆ (S \ support C) ∪ C.biUnion (fun B => T ∩ B) := by
    intro x hx
    by_cases hc : x ∈ support C
    · obtain ⟨B, hb, hxB⟩ := mem_support.mp hc
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B, hb, Finset.mem_inter.mpr ⟨hx, hxB⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨a.sub hx, hc⟩)
  have hnat := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le (s := C) (t := fun B => T ∩ B)) _))
  calc
    (T.card : ℝ) ≤ (S \ support C).card + ∑ B ∈ C, ((T ∩ B).card : ℝ) := by exact_mod_cast hnat
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum a.ports) _

/-- Lift with no additional exterior graph. In particular `U` can depend on
`b` and the partition, but the forward choices `T,J` cannot. -/
theorem Compression.lift (a : Compression C S F supply proxies fee left T J) (b : ℝ) (cov : Cover J b) :
    ∃ U ⊆ C.biUnion supply, (∀ B ∈ C, Expands (supply B \ U) B (left B)) ∧
      Cover (F ∪ U) (b + ∑ B ∈ C, fee B) := by
  simpa only [Finset.empty_union] using a.liftWith ∅ ∅ (by simp) (by intro x y he; simp at he) b
    (by simpa only [Finset.empty_union] using cov)

private theorem nilCompression (hg : On S F) : Compression ∅ S F supply proxies fee left S F := by
  refine ⟨Finset.Subset.rfl, hg, le_rfl, Finset.sdiff_subset, by simp, by simp, fun {_ _} _ _ => Iff.rfl, ?_⟩
  intro X W _ _ b cov
  exact ⟨∅, Finset.empty_subset _, by simp, by simpa using cov⟩

private theorem join_on {X Y : VSet} {G H : Edges} (g : On X G) (h : On Y H) : On (X ∪ Y) (G ∪ H) := by
  intro x y he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨hx, hy, hn⟩ := g he
    exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hn⟩
  · obtain ⟨hx, hy, hn⟩ := h he
    exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy, hn⟩

private theorem expands_spend_away {G U V : Edges} {A X : VSet} {h : ℝ}
    (exp : Expands (G \ U) A h) (onV : On X V) (hd : Disjoint A X) : Expands (G \ (U ∪ V)) A h := by
  apply expands_of_local_edges exp
  intro x hx y _ he
  obtain ⟨he, hu⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨he, fun hz => (Finset.mem_union.mp hz).elim hu
    (fun hv => Finset.disjoint_left.mp hd hx (onV hv).1)⟩

/-- Compose one move with a completed compression of the *modified* shell.
This is the lifting/ledger lemma; it does not know how either was chosen. -/
theorem Compression.prepend (tail : Compression R ((S \ B) ∪ P) (away F B ∪ K) supply proxies fee left T J)
    (m : Move S B F (supply B) (proxies B) (fee B) (left B) P K) (g : Shell (insert B R) S F)
    (notMem : B ∉ R) (hd : ∀ A ∈ R, Disjoint A B) (good : ∀ A ∈ insert B R, On A (supply A)) :
    Compression (insert B R) S F supply proxies fee left T J := by
  classical
  have hb := Finset.mem_insert_self B R
  have hBS := g.contains B hb
  have hBSup := subset_support hb
  have hRSup : support R ⊆ support (insert B R) := by
    intro x hx
    obtain ⟨A, ha, hv⟩ := mem_support.mp hx
    exact subset_support (Finset.mem_insert_of_mem ha) hv
  refine ⟨tail.sub.trans (m.vertices_subset hBS), tail.graph, tail.edges.trans m.edges_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
    exact tail.exterior (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨hs, fun h => hn (hBSup h)⟩), fun h => hn (hRSup h)⟩)
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | ha
    · apply le_trans _ m.order
      exact_mod_cast Finset.card_le_card (show T ∩ A ⊆ P by
        intro x hx
        obtain ⟨ht, hA⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp (tail.sub ht)).resolve_left (fun h => (Finset.mem_sdiff.mp h).2 hA))
    · exact tail.ports A ha
  · intro A hA x y he hx hy
    rcases Finset.mem_insert.mp hA with rfl | ha
    · have outside {v : ℕ} (hv : v ∈ A) : v ∉ support R := by
        intro hvR
        obtain ⟨D, hD, hvD⟩ := mem_support.mp hvR
        exact Finset.disjoint_left.mp (hd D hD) hvD hv
      exact m.free_self ((tail.off (outside hx) (outside hy)).mp he) hx hy
    · exact tail.free A ha he hx hy
  · intro x y hx hy
    exact (tail.off (fun h => hx (hRSup h)) (fun h => hy (hRSup h))).trans
      (m.off (fun h => hx (hBSup h)) (fun h => hy (hBSup h)))
  · intro X W hX hW b cov
    obtain ⟨V, hV, remV, covV⟩ := tail.liftWith X W (hX.mono_right hRSup) hW b cov
    -- Every tail supply edge lies in an original core of R, entirely off B.
    have onV : On (S \ B) V := by
      intro x y he
      obtain ⟨A, ha, heA⟩ := Finset.mem_biUnion.mp (hV he)
      have hAi := Finset.mem_insert_of_mem (b := B) ha
      obtain ⟨hx, hy, hn⟩ := good A hAi heA
      have sub : A ⊆ S \ B := fun _ hv => Finset.mem_sdiff.mpr
        ⟨g.contains A hAi hv, Finset.disjoint_left.mp (hd A ha) hv⟩
      exact ⟨sub hx, sub hy, hn⟩
    have onAway : On (S \ B) (away F B ∪ V) := by simpa using join_on (on_away (B := B) g.graph) onV
    -- Feed the same partition (not a restriction of it) to the local lift.
    have cv : Cover ((W ∪ (away F B ∪ V)) ∪ K) (b + ∑ A ∈ R, fee A) := by
      simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using covV
    obtain ⟨U, hU, remU, covU⟩ := m.lift (X ∪ (S \ B)) (W ∪ (away F B ∪ V))
      (Finset.disjoint_union_left.mpr ⟨hX.mono_right hBSup, Finset.sdiff_disjoint⟩) (join_on hW onAway) _ cv
    refine ⟨U ∪ V, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert]
      exact Finset.union_subset_union hU hV
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | ha
      · exact expands_spend_away remU onV Finset.disjoint_sdiff
      · have onU : On B U := fun {_ _} he => good B hb (hU he)
        simpa only [Finset.union_comm U V] using expands_spend_away (remV A ha) onU (hd A ha)
    · have eqG : ((W ∪ (away F B ∪ V)) ∪ incident F B) ∪ U = (W ∪ F) ∪ (U ∪ V) := by
        calc _ = (W ∪ (away F B ∪ incident F B)) ∪ (U ∪ V) := by ac_rfl
             _ = _ := by rw [away_union_incident]
      simpa only [eqG, Finset.sum_insert notMem, add_assoc, add_comm, add_left_comm] using covU

/-- Induction with an optional application-specific invariant. The step sees
only smaller vertex/edge budgets, but the *current* graph `G` on `T`. A step
can use `move_of_simulation` with a narrower exterior side and can preserve
`Inv` using the crossing certificate on this narrower side. -/
theorem compose_with (Inv : Finset VSet → VSet → Edges → Prop) (initial : Inv C S F) (g : Shell C S F)
    (hd : (C : Set VSet).PairwiseDisjoint id) (good : ∀ B ∈ C, On B (supply B))
    (step : ∀ (R : Finset VSet) (B T : VSet) (G : Edges), B ∉ R → insert B R ⊆ C → T ⊆ S → G.card ≤ F.card →
      Shell (insert B R) T G → Inv (insert B R) T G → ∃ P K,
        Move T B G (supply B) (proxies B) (fee B) (left B) P K ∧ Inv R ((T \ B) ∪ P) (away G B ∪ K)) :
    ∃ T J, Compression C S F supply proxies fee left T J := by
  classical
  suffices go : ∀ R ⊆ C, ∀ T G, T ⊆ S → G.card ≤ F.card → Shell R T G → Inv R T G →
      ∃ T' J, Compression R T G supply proxies fee left T' J from
    go C Finset.Subset.rfl S F Finset.Subset.rfl le_rfl g initial
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ T G _ _ sh _; exact ⟨T, G, nilCompression sh.graph⟩
  | @insert B R hB ih =>
    intro hC T G hT hG sh hi
    have hb := Finset.mem_insert_self B R
    have hRC := (Finset.subset_insert B R).trans hC
    have dis (A) (ha : A ∈ R) : Disjoint A B := hd (hRC ha) (hC hb) (fun e => hB (e ▸ ha))
    obtain ⟨P, K, m, hi'⟩ := step R B T G hB hC hT hG sh hi
    obtain ⟨T', J, tail⟩ := ih hRC _ _ ((m.vertices_subset (sh.contains B hb)).trans hT) (m.edges_le.trans hG)
      (m.shell sh dis) hi'
    exact ⟨T', J, tail.prepend m sh hB dis (fun A ha => good A (hC ha))⟩

/-- **General intercore composition.** A per-core simulation suffices for every
possible crossing graph of at most `F.card` edges on an exterior side in the
original `S \ B`. In particular no original incidence bound is reused. -/
theorem compose (g : Shell C S F) (hd : (C : Set VSet).PairwiseDisjoint id)
    (good : ∀ B ∈ C, On B (supply B))
    (sim : ∀ B ∈ C, ∀ L ⊆ S \ B, ∀ G : Edges, Across L B G → G.card ≤ F.card →
      Simulation B L (supply B) G (proxies B) (fee B) (left B)) :
    ∃ T J, Compression C S F supply proxies fee left T J := by
  apply compose_with (fun _ _ _ => True) trivial g hd good
  intro R B T G _ hC hT hG sh _
  have hb := Finset.mem_insert_self B R
  obtain ⟨P, K, _, m⟩ := move_of_simulation (S := T) Finset.Subset.rfl (sim B (hC hb) (T \ B)
    (Finset.sdiff_subset_sdiff_left B hT) _ (sh.across hb) ((Finset.card_le_card (incident_subset G B)).trans hG))
  exact ⟨P, K, m, trivial⟩

/-- Any part of the exact core remainder is a valid initial shell (including
when it contains arbitrary intercore edges). -/
theorem Shell.of_subset_remainder {E : Edges} {h : ℝ} (hg : On S E) (hc : Family S E h C)
    (hf : F ⊆ remainder E C) : Shell C S F := by
  refine ⟨fun {_ _} he => hg (mem_remainder_iff.mp (hf he)).1, hc.sub, ?_⟩
  intro B hb x y he hx hy
  obtain ⟨he', hout⟩ := mem_remainder_iff.mp (hf he)
  exact hout B hb (mem_inside_mk.mpr ⟨he', hx, hy⟩)

end EG.SimFamily
