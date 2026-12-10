import Submission.EG.NearRowsBridge

/-! Allocate all return routes while remembering the edge keys already used.
A run is an original path together with its list of oriented return bridges. -/

namespace EG.NearRows

abbrev Run := List ℕ × List Edge

structure RunOK (R : Finset ℕ) (E : Edges) (f : ℕ → ℕ) (L : ℕ) (t : Run) : Prop where
  len : t.2.length ≤ L
  tracks : Tracks f (f (t.1.getLastD 0)) t.2 (f (t.1.headD 0))
  ports : (t.2.flatMap word).Nodup
  good : ∀ b ∈ t.2, BridgeOK R E b

structure Allocation (R : Finset ℕ) (E : Edges) (f : ℕ → ℕ) (L : ℕ)
    (P : List (List ℕ)) (ts : List Run) : Prop where
  paths : ts.map Prod.fst = P
  runs : ∀ t ∈ ts, RunOK R E f L t
  size : (ts.flatMap Prod.snd).length ≤ P.length * L
  distinct : ((ts.flatMap Prod.snd).map key).Nodup

theorem allocate {W R : Finset ℕ} {E : Edges} {f : ℕ → ℕ} {M L : ℕ} {P : List (List ℕ)}
    (ho : On W E) (hsize : P.length * L + 2 * L * R.card < M)
    (route : ∀ p ∈ P, ∃ w : (coarse M f R E).Walk (f (p.getLastD 0)) (f (p.headD 0)),
      w.length ≤ L) : ∃ ts, Allocation R E f L P ts := by
  induction P with
  | nil => exact ⟨[], rfl, by simp, by simp, List.nodup_nil⟩
  | cons p P ih =>
    have htail : P.length * L + 2 * L * R.card < M :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right L (Nat.le_succ P.length)) _).trans_lt hsize
    obtain ⟨ts, ht⟩ := ih htail fun _ hp => route _ (List.mem_cons_of_mem _ hp)
    let used := ((ts.flatMap Prod.snd).map key).toFinset
    have hu : used.card ≤ P.length * L := by
      rw [List.toFinset_card_of_nodup ht.distinct, List.length_map]
      exact ht.size
    obtain ⟨w, hw⟩ := route p List.mem_cons_self
    obtain ⟨bs, hb⟩ := lift_walk ho ((Nat.add_le_add_right hu _).trans_lt htail) w hw
    refine ⟨(p, bs) :: ts, by simp [ht.paths], ?_, ?_, ?_⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hb.len.trans_le hw, hb.tracks, hb.ports, fun b h => (hb.safe b h).1⟩
      · exact ht.runs _ h
    · change (bs ++ ts.flatMap Prod.snd).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm (P.length * L)]
      exact Nat.add_le_add (hb.len.trans_le hw) ht.size
    · change ((bs ++ ts.flatMap Prod.snd).map key).Nodup
      rw [List.map_append, List.nodup_append']
      refine ⟨keys_nodup hb.ports, ht.distinct, ?_⟩
      intro k hk hused
      obtain ⟨b, h, rfl⟩ := List.mem_map.mp hk
      exact (hb.safe _ h).2 (List.mem_toFinset.mpr hused)

end EG.NearRows
