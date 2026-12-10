import Submission.EGBackupDefs

/-!
# Extraction rounds and prefix costs

The extraction oracle constructs a run at the specified times. Within a run,
the weak edge sets are nested. We can thus unroll later rounds in the presence
of disjoint, pending banks from an earlier round. This keeps those banks and
the final residue in a *single* cost, as needed for compression.
-/

namespace Erdos184.EG.BackupLedger

open Finset

variable {V : Type*} {E : Edges V} {S : Finset V} {N : ℕ} {t : ℕ → ℕ}

/- Building runs -/

/-- The empty run has just the initial weak edge set and no required steps. -/
def Run.nil (hl : Loopless E) (hs : Supported E S)
    (hc : E.card ≤ S.card * (2 ^ t 0) ^ 10000) : Run E S 0 t where
  w := fun _ ↦ E
  b := fun _ ↦ []
  start := rfl
  loop := fun _ _ ↦ hl
  supp := fun _ _ ↦ hs
  cap := fun i hi ↦ by simpa only [Nat.eq_zero_of_le_zero hi] using hc
  step := fun i hi ↦ (Nat.not_lt_zero i hi).elim

/-- Prepend one extraction to a run on its weak residue at the shifted times. -/
def Run.cons (q : Round E S (2 ^ t 0)) (tail : Run q.weak S N (fun i ↦ t (i + 1)))
    (hl : Loopless E) (hs : Supported E S) (hc : E.card ≤ S.card * (2 ^ t 0) ^ 10000) :
    Run E S (N + 1) t where
  w := fun | 0 => E | i + 1 => tail.w i
  b := fun | 0 => q.banks | i + 1 => tail.b i
  start := rfl
  loop := by
    rintro (_ | i) hi
    · exact hl
    · exact tail.loop i (Nat.le_of_succ_le_succ hi)
  supp := by
    rintro (_ | i) hi
    · exact hs
    · exact tail.supp i (Nat.le_of_succ_le_succ hi)
  cap := by
    rintro (_ | i) hi
    · exact hc
    · exact tail.cap i (Nat.le_of_succ_le_succ hi)
  step := by
    rintro (_ | i) hi
    · exact ⟨q, tail.start.symm, rfl⟩
    · exact tail.step i (Nat.lt_of_succ_lt_succ hi)

/-- Successive applications of `Extracts` at the prescribed times. Only the active
steps must exceed the threshold. The final time needs only the capacity handoff. -/
theorem exists_run {Ta : ℕ} (ha : Extracts V Ta) (h_t0 : ∀ i < N, Ta ≤ 2 ^ t i)
    (nextCap : ∀ i < N, (2 ^ t i) ^ 9995 ≤ (2 ^ t (i + 1)) ^ 10000)
    (hl : Loopless E) (hs : Supported E S) (hc : E.card ≤ S.card * (2 ^ t 0) ^ 10000) :
    Nonempty (Run E S N t) := by
  classical
  induction N generalizing E t with
  | zero => exact ⟨Run.nil hl hs hc⟩
  | succ n ih =>
    have h0 : 0 < n + 1 := Nat.zero_lt_succ n
    obtain ⟨q⟩ := ha _ (h_t0 0 h0) S E hl hs hc
    have hsub : q.weak ⊆ E := subset_union_right.trans q.kept
    have hc' := q.weakSmall.trans (Nat.mul_le_mul_left S.card (nextCap 0 h0))
    obtain ⟨tail⟩ := ih (E := q.weak) (t := fun i ↦ t (i + 1))
      (fun i hi ↦ h_t0 (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi ↦ nextCap (i + 1) (Nat.succ_lt_succ hi))
      (hl.mono hsub) (hs.mono_edges hsub) hc'
    exact ⟨Run.cons q tail hl hs hc⟩

/- Local information from the recorded extractions -/

namespace Run

variable (run : Run E S N t)

/-- Equality used internally by the pinned oracle records. Public statements
about unions and differences can use the caller's own decidable equality. -/
private noncomputable abbrev oracleDecEq (V : Type*) : DecidableEq (Sym2 V) := by
  classical exact inferInstance

/-- Both the banks and the next weak residue came from the current weak set. -/
theorem kept [d : DecidableEq (Sym2 V)] {i : ℕ} (hi : i < N) : bankEdges (run.b i) ∪ run.w (i + 1) ⊆ run.w i := by
  obtain rfl : d = oracleDecEq V := Subsingleton.elim ..
  obtain ⟨q, hw, hb⟩ := run.step i hi
  simpa only [← hw, ← hb] using q.kept

theorem w_succ_subset {i : ℕ} (hi : i < N) : run.w (i + 1) ⊆ run.w i := by
  classical
  exact subset_union_right.trans (run.kept hi)

/-- The weak sets are antitone up to and including the stopping index. -/
theorem w_subset {i r : ℕ} (hir : i ≤ r) (hr : r ≤ N) : run.w r ⊆ run.w i := by
  induction hir with
  | refl => exact Subset.rfl
  | @step k _ ih => exact (run.w_succ_subset (i := k) (by omega)).trans (ih (by omega))

theorem weak_small {i : ℕ} (hi : i < N) : (run.w (i + 1)).card ≤ S.card * (2 ^ t i) ^ 9995 := by
  obtain ⟨q, hw, _⟩ := run.step i hi
  simpa only [← hw] using q.weakSmall

/-- Even with overlap among their domains, the banks use at most the ambient support. -/
theorem u_le {i : ℕ} (hi : i < N) : run.u i ≤ S.card := by
  obtain ⟨q, _, hb⟩ := run.step i hi
  rw [Run.u, ← hb]
  exact card_le_card (bankUnion_subset_iff.mpr q.domains)

/-- Apply the dense oracle on a single bank's own support. -/
theorem bank_cost_per_vertex {Cd Td : ℕ} (hd : DenseBound V Cd Td) {i : ℕ} (hi : i < N)
    (hT : Td ≤ 2 ^ t i) {b : Bank V} (hb : b ∈ run.b i) : cost b.edges ≤ Cd * b.verts.card := by
  classical
  obtain ⟨q, _, hq⟩ := run.step i hi
  rw [← hq] at hb
  have hB : bankEdges q.banks ⊆ run.w i := subset_union_left.trans q.kept
  apply hd _ hT b.verts b.edges
    ((run.loop i hi.le).mono ((edges_subset_bankEdges hb).trans hB)) (q.supports b hb)
  · exact (q.sizes b hb).2.trans (Nat.le_mul_of_pos_left _ (by decide))
  · have hpow : (2 ^ t i : ℕ) ^ 9595 ≤ (2 ^ t i) ^ 9990 :=
      pow_le_pow_right₀ (Nat.two_pow_pos (t i)) (by decide : 9595 ≤ 9990)
    intro X hX
    exact (Nat.mul_le_mul_right _ hpow).trans (q.strong b hb X hX)

/-- Sum the bank costs, then use `overlap` to pass from the sum of the domain sizes
(counting multiplicities) to the size of their union. -/
theorem sum_bank_cost_le {Cd Td : ℕ} (hd : DenseBound V Cd Td) {i : ℕ} (hi : i < N)
    (hT : Td ≤ 2 ^ t i) : ((run.b i).map fun b ↦ cost b.edges).sum ≤ (8 * Cd) * run.u i := by
  obtain ⟨q, _, hb⟩ := run.step i hi
  calc
    _ ≤ ((run.b i).map fun b ↦ Cd * b.verts.card).sum :=
      List.sum_le_sum fun _ h ↦ run.bank_cost_per_vertex hd hi hT h
    _ = Cd * bankMass (run.b i) := List.sum_map_mul_left _ _ _
    _ ≤ Cd * (8 * run.u i) := Nat.mul_le_mul_left _ (by simpa only [Run.u, ← hb] using q.overlap)
    _ = _ := by ac_rfl

/-- Disjointness of bank edges allows the whole list to be unrolled for this price. -/
theorem bank_cost_le {Cd Td : ℕ} (hd : DenseBound V Cd Td) {i : ℕ} (hi : i < N)
    (hT : Td ≤ 2 ^ t i) : cost (bankEdges (run.b i)) ≤ (8 * Cd) * run.u i := by
  obtain ⟨q, _, hb⟩ := run.step i hi
  exact (cost_bankEdges_le (hb ▸ q.disjoint)).trans (run.sum_bank_cost_le hd hi hT)

/-- The cost of the discarded long pieces fits in this round's dyadic debit. -/
theorem long_cost_le [d : DecidableEq (Sym2 V)] {i : ℕ} (hi : i < N) :
    cost (run.w i \ (bankEdges (run.b i) ∪ run.w (i + 1))) ≤ S.card / 2 ^ t i := by
  obtain rfl : d = oracleDecEq V := Subsingleton.elim ..
  obtain ⟨q, hw, hb⟩ := run.step i hi
  rw [← hw, ← hb]
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos (t i))).mpr
  exact (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0 < 10))).trans q.debit

/-- A bank from a strictly earlier stage is disjoint from the current weak set. -/
theorem banks_disjoint_w {j r : ℕ} (hj : j < r) (hr : r ≤ N) :
    Disjoint (bankEdges (run.b j)) (run.w r) := by
  obtain ⟨q, hw, hb⟩ := run.step j (hj.trans_le hr)
  have hd := q.weakDisj
  rw [hw, hb] at hd
  exact hd.mono_right (run.w_subset hj hr)

theorem loopless_banks_union_w [DecidableEq (Sym2 V)] {j r : ℕ} (hj : j < r) (hr : r ≤ N) :
    Loopless (bankEdges (run.b j) ∪ run.w r) :=
  (run.loop j (hj.le.trans hr)).mono (union_subset
    (subset_union_left.trans (run.kept (hj.trans_le hr))) (run.w_subset hj.le hr))

/- Prefix accounting in a disjoint context -/

/-- Discard the long pieces while keeping `F` and both outputs of the round together. -/
private theorem keep_cost_le [DecidableEq (Sym2 V)] {F : Edges V} {i : ℕ} (hi : i < N) (hF : Disjoint F (run.w i)) :
    cost (F ∪ run.w i) ≤ cost (F ∪ (bankEdges (run.b i) ∪ run.w (i + 1))) + S.card / 2 ^ t i := by
  let K := bankEdges (run.b i) ∪ run.w (i + 1)
  have hk : K ⊆ run.w i := run.kept hi
  have hd : Disjoint (F ∪ K) (run.w i \ K) :=
    disjoint_union_left.mpr ⟨hF.mono_right sdiff_subset, disjoint_sdiff⟩
  calc
    cost (F ∪ run.w i) ≤ cost (F ∪ K) + cost (run.w i \ K) := by
      simpa only [union_assoc, union_sdiff_of_subset hk] using cost_union_le hd
    _ ≤ _ := Nat.add_le_add_left (run.long_cost_le hi) _

/-- Unroll the banks at `i` but not the pending edges `F`. The cost of `F` is
never split off; subadditivity is used only for genuinely disjoint edge sets. -/
theorem step_cost_in_context [DecidableEq (Sym2 V)] {Cd Td : ℕ} (hd : DenseBound V Cd Td) {i : ℕ} (hi : i < N)
    (hT : Td ≤ 2 ^ t i) {F : Edges V} (hF : Disjoint F (run.w i)) :
    cost (F ∪ run.w i) ≤ cost (F ∪ run.w (i + 1)) + (8 * Cd) * run.u i + S.card / 2 ^ t i := by
  have hsplit : Disjoint (F ∪ run.w (i + 1)) (bankEdges (run.b i)) :=
    disjoint_union_left.mpr ⟨hF.mono_right (subset_union_left.trans (run.kept hi)),
      (run.banks_disjoint_w (Nat.lt_succ_self i) hi).symm⟩
  apply (run.keep_cost_le hi hF).trans
  apply Nat.add_le_add_right
  rw [union_comm (bankEdges (run.b i)) (run.w (i + 1)), ← union_assoc]
  exact (cost_union_le hsplit).trans (Nat.add_le_add_left (run.bank_cost_le hd hi hT) _)

/-- Stage `j` is pending precisely when the prefix has passed it. -/
private noncomputable def pending (j r : ℕ) : Edges V :=
  if j < r then bankEdges (run.b j) else ∅

private theorem cost_prefix_pending [DecidableEq (Sym2 V)] {Cd Td : ℕ} (hd : DenseBound V Cd Td)
    (hTlarge : ∀ i < N, Td ≤ 2 ^ t i) (j : ℕ) {r : ℕ} (hr : r ≤ N) :
    cost E ≤ cost (run.pending j r ∪ run.w r) + (8 * Cd) * (∑ i ∈ range r, run.u i) +
      (∑ i ∈ range r, S.card / 2 ^ t i) := by
  induction r with
  | zero => simp [pending, run.start]
  | succ r ih =>
    have hi : r < N := hr
    have hstep : cost (run.pending j r ∪ run.w r) ≤
        cost (run.pending j (r + 1) ∪ run.w (r + 1)) + (8 * Cd) * run.u r + S.card / 2 ^ t r := by
      by_cases heq : j = r
      · -- Here the bank becomes pending: retain it in the cost instead of splitting it off.
        subst j
        have h := run.keep_cost_le (F := ∅) hi (by simp)
        simpa only [pending, if_neg (lt_irrefl r), if_pos (Nat.lt_succ_self r), empty_union] using
          h.trans (Nat.add_le_add_right (Nat.le_add_right _ ((8 * Cd) * run.u r)) _)
      · have hiff : j < r + 1 ↔ j < r := by omega
        simp only [pending, hiff]
        apply run.step_cost_in_context hd hi (hTlarge r hi)
        split_ifs with hj
        · exact run.banks_disjoint_w hj hi.le
        · simp
    calc
      cost E ≤ cost (run.pending j r ∪ run.w r) + (8 * Cd) * (∑ i ∈ range r, run.u i) +
          (∑ i ∈ range r, S.card / 2 ^ t i) := ih hi.le
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right hstep _) _
      _ = _ := by simp only [sum_range_succ, Nat.mul_add]; ac_rfl

/-- Charge the banks and long pieces of every stage in the prefix `[0,r)`. -/
theorem cost_prefix {Cd Td : ℕ} (hd : DenseBound V Cd Td) (hTlarge : ∀ i < N, Td ≤ 2 ^ t i)
    {r : ℕ} (hr : r ≤ N) :
    cost E ≤ cost (run.w r) + (8 * Cd) * (∑ i ∈ range r, run.u i) +
      (∑ i ∈ range r, S.card / 2 ^ t i) := by
  classical
  simpa only [pending, if_neg (lt_irrefl r), empty_union] using run.cost_prefix_pending hd hTlarge r hr

/-- Leave the peak banks in the final cost jointly with the weak residue. -/
theorem cost_prefix_skip [DecidableEq (Sym2 V)] {Cd Td : ℕ} (hd : DenseBound V Cd Td) (hTlarge : ∀ i < N, Td ≤ 2 ^ t i)
    {j r : ℕ} (hj : j < r) (hr : r ≤ N) :
    cost E ≤ cost (bankEdges (run.b j) ∪ run.w r) + (8 * Cd) * (∑ i ∈ range r, run.u i) +
      (∑ i ∈ range r, S.card / 2 ^ t i) := by
  simpa only [pending, if_pos hj] using run.cost_prefix_pending hd hTlarge j hr

/-- Apply the compression oracle to the unsplit peak and residue. The caller
supplies the time, weak-capacity, and peak-size inequalities. -/
theorem compress_at [d : DecidableEq (Sym2 V)] {Cc Tc : ℕ} (hc : Compresses V Cc Tc) {j r : ℕ} (hj : j < r) (hr : r ≤ N)
    (hT : Tc ≤ 2 ^ t j) (hweak : (run.w r).card ≤ S.card * (2 ^ t j) ^ 4)
    (hpeak : S.card < run.u j * 2 ^ t j) :
    ∃ (S' : Finset V) (E' : Edges V),
      S'.card ≤ S.card ∧ S.card ≤ 2 * S'.card ∧ run.u j ≤ Cc * (S.card - S'.card) ∧
      Supported E' S' ∧ Loopless E' ∧ E'.card ≤ (run.w r).card ∧
      cost (bankEdges (run.b j) ∪ run.w r) ≤ cost E' + Cc * run.u j + S.card / 2 ^ t j := by
  classical
  obtain rfl : d = oracleDecEq V := Subsingleton.elim ..
  obtain ⟨q, _, hb⟩ := run.step j (hj.trans_le hr)
  exact hc _ hT S (run.b j) (run.w r) (hb ▸ q.domains) (hb ▸ q.supports) (hb ▸ q.strong)
    (hb ▸ q.sizes) (hb ▸ q.disjoint) (run.loopless_banks_union_w hj hr) (run.supp r hr)
    (run.banks_disjoint_w hj hr) (hb ▸ q.overlap) hweak hpeak

end Run

/- Specialization to a scale itinerary -/

/-- On an itinerary, the cutoff supplies the extraction threshold on every active step. -/
theorem Itinerary.exists_run {t₀ L K Ta : ℕ} (I : Itinerary t₀ L K)
    (ha : Extracts V Ta) (hTa : Ta ≤ 2 ^ L) (hl : Loopless E) (hs : Supported E S)
    (hc : E.card ≤ S.card * (2 ^ t₀) ^ 10000) : Nonempty (Run E S I.count I.time) :=
  BackupLedger.exists_run ha (fun i hi ↦ hTa.trans (Nat.pow_le_pow_right (by decide) (I.active i hi)))
    I.nextCap hl hs (by simpa only [I.start] using hc)

/-- The extraction at `j + K` produces a residue small enough for compression at `j`. -/
theorem Itinerary.weak_window {t₀ L K : ℕ} (I : Itinerary t₀ L K) (run : Run E S I.count I.time)
    {j : ℕ} (hj : j + K < I.count) : (run.w (j + K + 1)).card ≤ S.card * (2 ^ I.time j) ^ 4 :=
  (run.weak_small hj).trans (Nat.mul_le_mul_left _ (I.window j hj))

end Erdos184.EG.BackupLedger
