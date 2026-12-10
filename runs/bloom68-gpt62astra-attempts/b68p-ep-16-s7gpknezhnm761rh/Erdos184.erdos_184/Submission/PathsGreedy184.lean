import Submission.PathsExchange184

/-! # Following unused edges with a spare path start

Keep a distinguished start at each vertex, plus a spare start at the current
vertex `w`. Inserting an unused incident edge moves the spare to its other
end. If the walk gets stuck, retire `w` from the support of the unused graph;
this pays for a singleton path carrying a new spare start elsewhere.
-/

namespace EG184.PathPartition

variable {V : Type*}

/-- `R` is the set of remaining edges, supported on `W`. In a restart we
increase the number of routes by one but decrease `W.card` by one. -/
private theorem finish (U W : Finset V) (E R : Finset (Sym2 V))
    (D : Multiset (Route V)) (w : V) (onE : On E U) (onR : On R W)
    (hW : W ⊆ U) (hw : w ∈ W) (hg : Good U D) (account : edges D + R.val = E.val)
    (reserve : U.val + {w} ≤ starts D) :
    ∃ Q, Good U Q ∧ edges Q = E.val ∧ Q.card + 1 ≤ D.card + W.card := by
  classical
  have base : U.val ≤ starts D := (Multiset.le_add_right ..).trans reserve
  by_cases step : ∃ x, s(x,w) ∈ R
  · obtain ⟨x, h⟩ := step
    have hx := onR x w h
    have nd : (edges D + R.val).Nodup := account ▸ E.nodup
    have inE {e} (he : e ∈ edges D) : e ∈ E := by
      change e ∈ E.val; rw [← account]; exact Multiset.mem_add.mpr (.inl he)
    obtain ⟨D', gd', ed', sd'⟩ := exchange U D x w hg (Multiset.nodup_add.mp nd).1
      (fun he => Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 he h)
      hx.2.2 (hW hx.1) (Multiset.subset_of_le base (hW hw))
      (fun v he => Multiset.subset_of_le base (onE x v (inE he)).2.1)
    have hcard : D'.card = D.card := by simpa [starts] using congrArg Multiset.card sd'
    have acc' : edges D' + (R.erase s(x,w)).val = E.val := by
      rw [ed', add_assoc, Finset.erase_val, Multiset.singleton_add,
        Multiset.cons_erase (show s(x,w) ∈ R.val from h), account]
    have res' : U.val + {x} ≤ starts D' := by
      apply (Multiset.add_le_add_iff_right (u := {w})).mp
      rw [sd', add_right_comm]; exact add_le_add_left reserve _
    obtain ⟨Q, gQ, eQ, hQ⟩ := finish U W E (R.erase s(x,w)) D' x onE
      (fun a b he => onR a b (Finset.mem_of_mem_erase he)) hW hx.1 gd' acc' res'
    exact ⟨Q, gQ, eQ, hcard ▸ hQ⟩
  · rcases R.eq_empty_or_nonempty with rfl | hR
    · exact ⟨D, hg, by simpa using account, by have := Finset.card_pos.mpr ⟨w, hw⟩; omega⟩
    · have onR' : On R (W.erase w) := by
        intro a b he
        obtain ⟨ha, hb, hn⟩ := onR a b he
        refine ⟨Finset.mem_erase.mpr ⟨?_, ha⟩, Finset.mem_erase.mpr ⟨?_, hb⟩, hn⟩
        · rintro rfl; exact step ⟨b, Sym2.eq_swap ▸ he⟩
        · rintro rfl; exact step ⟨a, he⟩
      obtain ⟨p, q, hpq⟩ := Sym2.exists.mp hR
      have hp := (onR' p q hpq).1
      let D' := (p, []) ::ₘ D
      have g' : Good U D' := (good_cons ..).mpr ⟨by simpa using hW (Finset.mem_of_mem_erase hp), hg⟩
      have res' : U.val + {p} ≤ starts D' := by
        rw [add_comm, starts_cons]; exact add_le_add_right base _
      obtain ⟨Q, gQ, eQ, hQ⟩ := finish U (W.erase w) E R D' p onE onR'
        ((Finset.erase_subset ..).trans hW) hp g' (by simpa [D'] using account) res'
      refine ⟨Q, gQ, eQ, ?_⟩
      simp only [D', Multiset.card_cons] at hQ
      have := Finset.card_erase_add_one hw
      omega
termination_by W.card + R.card
decreasing_by all_goals classical
              all_goals first | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem h) _
                              | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hw) _

/-- The internal multiset statement; zero-edge routes are allowed here. -/
theorem route_partition (U : Finset V) (E : Finset (Sym2 V)) (onE : On E U) :
    ∃ D, Good U D ∧ edges D = E.val ∧ D.card ≤ 2 * U.card := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, by simp [Good], by simp [edges], by simp⟩
  obtain ⟨w, x, h⟩ := Sym2.exists.mp hE
  have hw := (onE w x h).1
  let D : Multiset (Route V) := U.val.map (fun v => (v, []))
  have hg : Good U D := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hp
    simpa using hv
  have hs : starts D = U.val := by simp [D, starts, Multiset.map_map]
  have he : edges D = 0 := by simp [D, edges, Multiset.bind_map]
  obtain ⟨Q, gQ, eQ, size⟩ := finish U U E E ((w, []) ::ₘ D) w onE onE (by rfl) hw
    ((good_cons ..).mpr ⟨by simpa using hw, hg⟩) (by simp [he]) (by simp [hs, add_comm])
  refine ⟨Q, gQ, eQ, ?_⟩
  simp only [Multiset.card_cons, D, Multiset.card_map, Finset.card_val] at size
  omega

end EG184.PathPartition
