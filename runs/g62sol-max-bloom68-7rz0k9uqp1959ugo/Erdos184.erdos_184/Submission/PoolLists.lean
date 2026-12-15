import Submission.PoolBasic

/-!
# Ranked lists in cut-dense cores

At each step, add the outside vertices supplied by cut density and put them
strictly after all the vertices already reached. The number left over shrinks
by a factor of `1 - d / 2`. Since the initial set is large, even a vertex added
in the first step has a large list of earlier neighbors.
-/

namespace Erdos184.Pool

open CutDense

variable {V I : Type*} [DecidableEq V]

private theorem exists_rank_stage {G : SimpleGraph V} {s a : Finset V} {d : ℝ} {m : ℕ}
    (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (ha : a ⊆ s) (hne : a.Nonempty) (hm : (m : ℝ) ≤ d / 2 * (a.card : ℝ))
    (D : ℕ) :
    ∃ b : Finset V, a ⊆ b ∧ b ⊆ s ∧
      ((s \ b).card : ℝ) ≤ (1 - d / 2) ^ D * (s.card : ℝ) ∧
      ∃ rank : V → ℕ, ∀ v ∈ b, (rank v = 0 ↔ v ∈ a) ∧ rank v ≤ D ∧
        (0 < rank v → m ≤ (earlierNeighbors G b rank v).card) := by
  classical
  induction D with
  | zero =>
    refine ⟨a, Finset.Subset.rfl, ha, ?_, fun _ ↦ 0, fun v hv ↦ ?_⟩
    · simpa using (show ((s \ a).card : ℝ) ≤ (s.card : ℝ) by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
    · simp [hv]
  | succ D ih =>
    obtain ⟨b, hab, hbs, hb, rank, hrank⟩ := ih
    obtain ⟨t, ht, htc, hdeg⟩ := hdense.exists_growth_step hd hbs (hne.mono hab)
    let b' := b ∪ t
    have hb's : b' ⊆ s := Finset.union_subset hbs (ht.trans Finset.sdiff_subset)
    have hdiff : s \ b' = (s \ b) \ t := by
      ext w
      simp only [b', Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hrem : ((s \ b').card : ℝ) + (t.card : ℝ) = ((s \ b).card : ℝ) := by
      rw [hdiff, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card ht]
    have hshrink : ((s \ b').card : ℝ) ≤ (1 - d / 2) * ((s \ b).card : ℝ) := by
      linarith only [hrem, htc]
    have hcard : ((s \ b').card : ℝ) ≤ (1 - d / 2) ^ (D + 1) * (s.card : ℝ) := by
      calc
        _ ≤ (1 - d / 2) * ((1 - d / 2) ^ D * (s.card : ℝ)) :=
          hshrink.trans (mul_le_mul_of_nonneg_left hb (by linarith))
        _ = _ := by rw [pow_succ]; ring
    let rank' (v : V) := if v ∈ b then rank v else D + 1
    have hb' : b ⊆ b' := Finset.subset_union_left
    refine ⟨b', hab.trans hb', hb's, hcard, rank', fun v hv ↦ ?_⟩
    by_cases hvb : v ∈ b
    · have e : rank' v = rank v := if_pos hvb
      obtain ⟨hz, hle, hprev⟩ := hrank v hvb
      refine ⟨e ▸ hz, e ▸ le_trans hle (Nat.le_succ _), fun hp ↦ ?_⟩
      refine (hprev (e ▸ hp)).trans (Finset.card_le_card ?_)
      intro w hw
      obtain ⟨hwb, hAdj, hlt⟩ := mem_earlierNeighbors.mp hw
      exact mem_earlierNeighbors.mpr ⟨hb' hwb, hAdj,
        by simpa only [rank', if_pos hwb, if_pos hvb] using hlt⟩
    · have hvt : v ∈ t := (Finset.mem_union.mp hv).resolve_left hvb
      have e : rank' v = D + 1 := if_neg hvb
      refine ⟨by simp [e, show v ∉ a from fun hva ↦ hvb (hab hva)], e ▸ le_rfl, fun _ ↦ ?_⟩
      have hmn : (m : ℝ) ≤ (degreeIn G b v : ℝ) := by
        have hcardab : (a.card : ℝ) ≤ (b.card : ℝ) := by exact_mod_cast Finset.card_le_card hab
        exact hm.trans ((mul_le_mul_of_nonneg_left hcardab (by positivity)).trans (hdeg v hvt))
      have hsub : neighbors G b v ⊆ earlierNeighbors G b' rank' v := by
        intro w hw
        obtain ⟨hwb, hAdj⟩ := mem_neighbors.mp hw
        exact mem_earlierNeighbors.mpr ⟨hb' hwb, hAdj, by
          rw [e, show rank' w = rank w from if_pos hwb]
          exact Nat.lt_succ_of_le (hrank w hwb).2.1⟩
      exact (by exact_mod_cast hmn : m ≤ degreeIn G b v).trans
        (by rw [← card_neighbors]; exact Finset.card_le_card hsub)

/-- Rank the vertices of a cut-dense set, starting from any prescribed nonempty
set `a`. The depth hypothesis is a geometric bound; no real-power asymptotics
are needed in the conclusion. -/
theorem exists_rank_from_set {G : SimpleGraph V} {s a : Finset V} {d : ℝ} {m D : ℕ}
    (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (ha : a ⊆ s) (hne : a.Nonempty) (hm : (m : ℝ) ≤ d / 2 * (a.card : ℝ))
    (hdepth : (1 - d / 2) ^ D * (s.card : ℝ) < 1) :
    ∃ rank : V → ℕ, ∀ v ∈ s, (rank v = 0 ↔ v ∈ a) ∧ rank v ≤ D ∧
      (0 < rank v → m ≤ (earlierNeighbors G s rank v).card) := by
  obtain ⟨b, _, hbs, hb, rank, hrank⟩ := exists_rank_stage hdense hd hd' ha hne hm D
  have hzero : ((s \ b).card : ℝ) < (1 : ℝ) := hb.trans_lt hdepth
  have hcard : (s \ b).card < 1 := by exact_mod_cast hzero
  have hsb : s ⊆ b := Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcard))
  rw [Finset.Subset.antisymm hbs hsb] at hrank
  exact ⟨rank, hrank⟩

/-- A local routing certificate on a single core. Rank zero is precisely the
target's open neighborhood in the core. All other vertices have large lists of
neighbors of strictly smaller rank. -/
structure IsRanked (G : SimpleGraph V) (s : Finset V) (y : V) (rank : V → ℕ)
    (m D : ℕ) : Prop where
  zero_iff : ∀ v ∈ s, rank v = 0 ↔ G.Adj y v
  depth : ∀ v ∈ s, rank v ≤ D
  earlier : ∀ v ∈ s, 0 < rank v → m ≤ (earlierNeighbors G s rank v).card

/-- Grow ranks from the open neighborhood of the target. Its degree lower
bound `δ` guarantees list size at least `m` when `m ≤ (d / 2) * δ`. -/
theorem exists_ranked {G : SimpleGraph V} {s : Finset V} {y : V} {d δ : ℝ} {m D : ℕ}
    (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hδ : 0 < δ) (hdeg : δ ≤ (degreeIn G s y : ℝ)) (hm : (m : ℝ) ≤ d / 2 * δ)
    (hdepth : (1 - d / 2) ^ D * (s.card : ℝ) < 1) :
    ∃ rank : V → ℕ, IsRanked G s y rank m D := by
  have hcard : 0 < ((neighbors G s y).card : ℝ) := by
    rw [card_neighbors]
    exact hδ.trans_le hdeg
  have hne : (neighbors G s y).Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
  obtain ⟨rank, hrank⟩ := exists_rank_from_set hdense hd hd' (neighbors_subset G s y) hne
    (hm.trans (mul_le_mul_of_nonneg_left (by simpa only [card_neighbors] using hdeg)
      (by positivity))) hdepth
  refine ⟨rank, ⟨fun v hv ↦ ?_, fun v hv ↦ (hrank v hv).2.1, fun v hv ↦ (hrank v hv).2.2⟩⟩
  simpa only [mem_neighbors, hv, true_and] using (hrank v hv).1

/-- Simultaneous ranks for every target, with one depth bound for all fibres. -/
theorem exists_core_ranks (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    {d δ : ℝ} {m D : ℕ} (hd : 0 ≤ d) (hd' : d ≤ 2) (hδ : 0 < δ)
    (hdense : ∀ y ∈ s, IsCutDense G d (core s cluster (cluster y)))
    (hdeg : ∀ y ∈ s, δ ≤ (degreeIn G (core s cluster (cluster y)) y : ℝ))
    (hm : (m : ℝ) ≤ d / 2 * δ) (hdepth : (1 - d / 2) ^ D * (s.card : ℝ) < 1) :
    ∃ rank : V → V → ℕ, ∀ y ∈ s, IsRanked G (core s cluster (cluster y)) y (rank y) m D := by
  classical
  have h (y : V) : ∃ r : V → ℕ, y ∈ s → IsRanked G (core s cluster (cluster y)) y r m D := by
    by_cases hy : y ∈ s
    · have hcard : ((core s cluster (cluster y)).card : ℝ) ≤ (s.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (core_subset s cluster (cluster y))
      have hdc : (1 - d / 2) ^ D * ((core s cluster (cluster y)).card : ℝ) < 1 :=
        (mul_le_mul_of_nonneg_left hcard (pow_nonneg (by linarith) _)).trans_lt hdepth
      obtain ⟨r, hr⟩ := exists_ranked (hdense y hy) hd hd' hδ (hdeg y hy) hm hdc
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨fun _ ↦ 0, fun hy' ↦ (hy hy').elim⟩
  choose rank hrank using h
  exact ⟨rank, hrank⟩

end Erdos184.Pool
