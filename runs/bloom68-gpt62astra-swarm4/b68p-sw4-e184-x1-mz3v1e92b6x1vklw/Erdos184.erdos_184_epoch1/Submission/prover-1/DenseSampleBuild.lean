import Submission.DenseSamplePairs

/-!
# Deterministic assembly of the dense sample

From a preliminary set satisfying the local tests, remove the saturated vertices of
nontruncated interfaces. Thereafter every client edge of such an interface is in the
chosen family. Tiny interfaces can be discarded altogether at linear cost; on the
other interfaces the sampled load controls the supply/demand comparison.
-/

open SimpleGraph Finset

namespace EGDense.SampleAux

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {b : ℕ}

abbrev PairIdx (b : ℕ) := Fin (b ^ 4) × Fin (b ^ 4)

theorem card_pairIdx (b : ℕ) : Fintype.card (PairIdx b) = b ^ 8 := by
  simp only [PairIdx, Fintype.card_prod, Fintype.card_fin, ← pow_add]

abbrev Interfaces (C : CellData G b) := (p : PairIdx b) →
  Interface (between G C.lab p.1 p.2) (32 * Fintype.card V) (b ^ 40)

noncomputable def chooseInterfaces (C : CellData G b) : Interfaces C :=
  fun _ ↦ Classical.choice (exists_interface ..)

variable {C : CellData G b}

/-- Only a nontruncated increasing pair forces vertices out of the sample. -/
private noncomputable def forceAt (P : Interfaces C) (p : PairIdx b) : Finset V :=
  if p.1 < p.2 ∧ (P p).edges.card < 32 * Fintype.card V then saturated (P p) else ∅

open Classical in
noncomputable def forced (P : Interfaces C) : Finset V := univ.biUnion (forceAt P)

private theorem forceAt_le (P : Interfaces C) (p : PairIdx b) :
    (forceAt P p).card * b ^ 40 ≤ 64 * Fintype.card V := by
  unfold forceAt
  split_ifs
  · have h := saturated_budget (P p) (fun e he ↦ (mem_between.mp he).2.2.ne)
    calc _ ≤ 2 * (32 * Fintype.card V) := h
         _ = _ := by rw [← Nat.mul_assoc]
  · simp

/-- Charge each vertex in the union to a saturated pair, using at most `64*n`
incidences per pair. No division or rounding is needed. -/
theorem forced_small (P : Interfaces C) (hb : 2 ≤ b) :
    10000 * (forced P).card ≤ Fintype.card V := by
  classical
  have hsum : (forced P).card * b ^ 40 ≤ b ^ 8 * (64 * Fintype.card V) := calc
    _ ≤ (∑ p, (forceAt P p).card) * b ^ 40 := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p, (forceAt P p).card * b ^ 40 := sum_mul ..
    _ ≤ ∑ _p : PairIdx b, 64 * Fintype.card V := sum_le_sum fun p _ ↦ forceAt_le P p
    _ = _ := by simp only [sum_const, card_univ, Nat.nsmul_eq_mul, card_pairIdx]
  have hgap : b ^ 8 * 640000 ≤ b ^ 40 := calc
    _ ≤ b ^ 8 * b ^ 32 := Nat.mul_le_mul_left _
      ((by decide : 640000 ≤ (2 : ℕ) ^ 32).trans (Nat.pow_le_pow_left hb 32))
    _ = _ := (pow_add b 8 32).symm
  have hbpos : 0 < b := by omega
  apply Nat.le_of_mul_le_mul_left (c := 64 * b ^ 8) _ (by positivity)
  calc (64 * b ^ 8) * (10000 * (forced P).card) = (forced P).card * (b ^ 8 * 640000) := by ring
       _ ≤ (forced P).card * b ^ 40 := Nat.mul_le_mul_left _ hgap
       _ ≤ b ^ 8 * (64 * Fintype.card V) := hsum
       _ = _ := by ac_rfl

/-- Away from the forced vertices, every edge of a nontruncated pair was chosen. -/
private theorem captured (P : Interfaces C) {p : PairIdx b} (hinc : p.1 < p.2)
    (hshort : (P p).edges.card < 32 * Fintype.card V) {e : V × V}
    (he : e ∈ between G C.lab p.1 p.2) (hl : e.1 ∉ forced P) (hr : e.2 ∉ forced P) :
    e ∈ (P p).edges := by
  classical
  by_contra hout
  have charge {v : V} (h : load (P p).edges v = b ^ 40) : v ∈ forced P :=
    mem_biUnion.mpr ⟨p, mem_univ _, by simp [forceAt, hinc, hshort, saturated, h]⟩
  rcases (P p).blocked hshort e he hout with h | h
  · exact hl (charge h)
  · exact hr (charge h)

open Classical in
/-- An upper bound on the list of singleton deletions: on tiny pairs we need only
list the chosen edges, not the entire interface. -/
private noncomputable def tinyAt (P : Interfaces C) (p : PairIdx b) : Finset (Sym2 V) :=
  if p.1 < p.2 ∧ (P p).edges.card < b ^ 90 then
    (P p).edges.image (fun e ↦ s(e.1, e.2)) else ∅

open Classical in
private noncomputable def tiny (P : Interfaces C) : Finset (Sym2 V) :=
  univ.biUnion (tinyAt P)

open Classical in
private theorem tiny_small (P : Interfaces C) (hb : 0 < b) (hlo : b ^ 99 ≤ Fintype.card V) :
    (tiny P).card ≤ Fintype.card V := calc
  _ ≤ (univ : Finset (PairIdx b)).card * b ^ 90 := by
    apply card_biUnion_le_card_mul
    intro p _
    unfold tinyAt
    split_ifs with h
    · exact card_image_le.trans h.2.le
    · simp
  _ = b ^ 98 := by rw [card_univ, card_pairIdx, ← pow_add]
  _ ≤ b ^ 99 := Nat.pow_le_pow_right hb (by decide)
  _ ≤ _ := hlo

open Classical in
private theorem mem_tiny (P : Interfaces C) {p : PairIdx b} (hinc : p.1 < p.2)
    (htiny : (P p).edges.card < b ^ 90) {e : V × V} (he : e ∈ (P p).edges) :
    s(e.1, e.2) ∈ tiny P := mem_biUnion.mpr ⟨p, mem_univ _, by
      rw [tinyAt, if_pos ⟨hinc, htiny⟩]; exact mem_image_of_mem _ he⟩

private noncomputable def residual (P : Interfaces C) (S : Finset V) : SimpleGraph V :=
  (inside G S).deleteEdges (tiny P : Set (Sym2 V))

open Classical in
private theorem omitted_le (P : Interfaces C) (S : Finset V) :
    ((inside G S).edgeFinset \ (residual P S).edgeFinset).card ≤ (tiny P).card := by
  classical
  rw [residual, edgeFinset_deleteEdges]
  apply card_le_card
  intro e he
  obtain ⟨hin, hn⟩ := mem_sdiff.mp he
  exact not_not.mp (fun hout ↦ hn (mem_sdiff.mpr ⟨hin, hout⟩))

private theorem residual_mem (P : Interfaces C) {p : PairIdx b} {S : Finset V} {e : V × V}
    (he : e ∈ between (residual P S) C.lab p.1 p.2) :
    e ∈ between G C.lab p.1 p.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ s(e.1, e.2) ∉ tiny P := by
  obtain ⟨hi, hj, he'⟩ := mem_between.mp he
  obtain ⟨hadj, hout⟩ := deleteEdges_adj.mp he'
  have hh := ((fromEdgeSet_adj _).mp hadj).1
  exact ⟨mem_between.mpr ⟨hi, hj, hh.1⟩, hh.2 _ (Sym2.mem_mk_left ..),
    hh.2 _ (Sym2.mem_mk_right ..), hout⟩

open Classical in
private noncomputable def bridges (P : Interfaces C) (S : Finset V) (p : PairIdx b) :=
  (P p).edges.filter fun e ↦ p.1 < p.2 ∧ e.1 ∉ S ∧ e.2 ∉ S

private theorem bridges_eq (P : Interfaces C) {p : PairIdx b} (hinc : p.1 < p.2) (S : Finset V) :
    bridges P S p = outside (P p).edges S := by
  classical simp [bridges, outside, hinc, not_or]

open Classical in
private theorem supply_le (P : Interfaces C) (hb : 0 < b) (hlo : b ^ 99 ≤ Fintype.card V)
    (S₀ : Finset V) (htest : ∀ p, b ^ 90 ≤ (P p).edges.card →
        4 * ∑ v ∈ S₀, load (P p).edges v ≤ 2 * (P p).edges.card)
    (p : PairIdx b) (hinc : p.1 < p.2) :
    let S := S₀ \ forced P
    min (between (residual P S) C.lab p.1 p.2).card (8 * Fintype.card V) ≤ (bridges P S p).card := by
  classical
  let S := S₀ \ forced P
  change min (between (residual P S) C.lab p.1 p.2).card _ ≤ (bridges P S p).card
  rw [bridges_eq _ hinc]
  let A := (P p).edges
  have hcounts (hbig : b ^ 90 ≤ A.card) :
      2 * (touched A S).card ≤ A.card ∧ A.card ≤ 2 * (outside A S).card := by
    have hmono : ∑ v ∈ S, load A v ≤ ∑ v ∈ S₀, load A v := sum_le_sum_of_subset sdiff_subset
    have ht := touched_le_load A S
    have hsum := touched_add_outside A S
    have hw : 4 * ∑ v ∈ S₀, load A v ≤ 2 * A.card := htest p hbig
    omega
  by_cases hfull : A.card = 32 * Fintype.card V
  · -- Truncated: there are enough bridges even for the global path budget.
    have h₁ : b ^ 90 ≤ Fintype.card V := (Nat.pow_le_pow_right hb (by decide : 90 ≤ 99)).trans hlo
    have hlarge : b ^ 90 ≤ A.card := by omega
    have := (hcounts hlarge).2
    apply (min_le_right ..).trans
    change 8 * Fintype.card V ≤ (outside A S).card
    omega
  · -- Not truncated: the client has no unchosen interface edges.
    have hshort : A.card < 32 * Fintype.card V := lt_of_le_of_ne (P p).bound hfull
    have hkeep {e : V × V} (he : e ∈ between (residual P S) C.lab p.1 p.2) :
        e ∈ A ∧ e.1 ∈ S ∧ s(e.1, e.2) ∉ tiny P := by
      obtain ⟨hG, hl, hr, hout⟩ := residual_mem P (p := p) he
      exact ⟨captured P hinc hshort hG (mem_sdiff.mp hl).2 (mem_sdiff.mp hr).2, hl, hout⟩
    by_cases hbig : b ^ 90 ≤ A.card
    · have hsub : between (residual P S) C.lab p.1 p.2 ⊆ touched A S := fun _ he ↦
        mem_filter.mpr ⟨(hkeep he).1, Or.inl (hkeep he).2.1⟩
      apply (min_le_left ..).trans <| (card_le_card hsub).trans ?_
      obtain ⟨h₁, h₂⟩ := hcounts hbig
      change (touched A S).card ≤ (outside A S).card
      omega
    · have hz : between (residual P S) C.lab p.1 p.2 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact (hkeep he).2.2 (mem_tiny P hinc (lt_of_not_ge hbig) (hkeep he).1)
      simp [hz]

open Classical in
/-- Deterministic assembly. The only requirements on the preliminary sample are
marked retention, local option counts, and upper bounds for the big-pair tests. -/
theorem assemble (C : CellData G b) (F : FanData G b C) (P : Interfaces C)
    (hb : 2 ≤ b) (hlo : b ^ 99 ≤ Fintype.card V)
    (T S₀ : Finset V) (hT : Fintype.card V ≤ 8 * T.card)
    (hmarked : T.card ≤ 64 * (S₀ ∩ T).card)
    (hstart : ∀ x, b ^ 87 ≤ ((nb G (fiber C.lab (C.lab x)) x) \ S₀).card)
    (hdown : ∀ y x, C.lab x = C.lab y → F.level y x ≠ 0 → b ^ 87 ≤ (F.down y x \ S₀).card)
    (htest : ∀ p, b ^ 90 ≤ (P p).edges.card →
        4 * ∑ v ∈ S₀, load (P p).edges v ≤ 2 * (P p).edges.card) :
    Nonempty (Sample G b C F T) := by
  classical
  let S := S₀ \ forced P
  have hsub : S ⊆ S₀ := sdiff_subset
  have hbpos : 0 < b := by omega
  refine ⟨{ S := S, marked := ?_, client := residual P S, le_inside := deleteEdges_le ..,
            omitted := (omitted_le P S).trans (tiny_small P hbpos hlo),
            start_options := fun x ↦ (hstart x).trans (card_le_card (sdiff_subset_sdiff_right _ hsub)),
            down_options := fun y x hl hn ↦ (hdown y x hl hn).trans
              (card_le_card (sdiff_subset_sdiff_right _ hsub)),
            bridge := fun i j ↦ bridges P S (i,j), bridge_sub := ?_, bridge_cap := ?_,
            supply := fun i j hij ↦ supply_le P hbpos hlo S₀ htest (i,j) hij }⟩
  · have hcharge : (T ∩ S₀).card ≤ (T ∩ S).card + (forced P).card := by
      simpa only [S, ← inter_sdiff_assoc] using
        (card_le_card_sdiff_add_card : (T ∩ S₀).card ≤ ((T ∩ S₀) \ forced P).card + (forced P).card)
    rw [inter_comm] at hmarked
    have := forced_small P hb
    omega
  · intro i j e he
    obtain ⟨hm, _, hl, hr⟩ := mem_filter.mp he
    exact ⟨(P (i,j)).sub hm, hl, hr⟩
  · intro i j v
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ((P (i,j)).load_le v)

end EGDense.SampleAux
