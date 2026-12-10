import FormalConjecturesUtil

/-! # Small witnesses for the failure of a bounded hitting set

A family of sets of size at most `L` has a transversal of size at most `k` as
soon as this holds on all ground sets of size at most `(L+1)^(k+1)`.
-/

namespace Erdos74

/-- A bounded search tree records a small witness to the fact that a
family of bounded sets has transversal number greater than `k`. -/
theorem noTransversal_witness {α : Type*} (F : Set (Finset α)) (L k : ℕ)
    (hL : ∀ b ∈ F, b.card ≤ L)
    (h : ¬ ∃ E : Finset α, E.card ≤ k ∧ ∀ b ∈ F, ∃ x ∈ E, x ∈ b) :
    ∃ s : Finset α, s.card ≤ (L + 1) ^ (k + 1) ∧
      ¬ ∃ E : Finset α, E.card ≤ k ∧ ∀ b ∈ F, b ⊆ s → ∃ x ∈ E, x ∈ b := by
  classical
  induction k generalizing F with
  | zero =>
    have hb : ∃ b, b ∈ F := by
      by_contra! hF
      exact h ⟨∅, by simp, fun b hb => (hF b hb).elim⟩
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, by simpa using (Nat.le_succ_of_le (hL b hb)), ?_⟩
    intro ⟨E, hE, hhit⟩
    have hempty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hempty] using hhit b hb (by rfl)
  | succ k ih =>
    have hb : ∃ b, b ∈ F := by
      by_contra! hF
      exact h ⟨∅, by simp, fun b hb => (hF b hb).elim⟩
    obtain ⟨b, hb⟩ := hb
    let F' (x : b) : Set (Finset α) := {d | d ∈ F ∧ (x : α) ∉ d}
    have hh (x : b) : ∃ s : Finset α, s.card ≤ (L + 1) ^ (k + 1) ∧
        ¬ ∃ E : Finset α, E.card ≤ k ∧ ∀ d ∈ F' x, d ⊆ s → ∃ z ∈ E, z ∈ d := by
      refine ih (F' x) (fun d hd => hL d hd.1) ?_
      rintro ⟨E, hE, hhit⟩
      apply h
      refine ⟨insert (x : α) E, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro d hd
      by_cases hxd : (x : α) ∈ d
      · exact ⟨x, Finset.mem_insert_self .., hxd⟩
      · obtain ⟨a, ha, had⟩ := hhit d ⟨hd, hxd⟩
        exact ⟨a, Finset.mem_insert_of_mem ha, had⟩
    choose s hs hn using hh
    let S := b ∪ b.attach.biUnion s
    have hsub (x : b) : s x ⊆ S :=
      (Finset.subset_biUnion_of_mem s (Finset.mem_attach _ _)).trans Finset.subset_union_right
    refine ⟨S, ?_, ?_⟩
    · have hcard : (b.attach.biUnion s).card ≤ b.card * ((L+1)^(k+1)) := calc
        _ ≤ ∑ x ∈ b.attach, (s x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ b.attach, (L+1)^(k+1) := Finset.sum_le_sum fun x _ => hs x
        _ = _ := by simp
      calc S.card ≤ b.card + (b.attach.biUnion s).card := Finset.card_union_le ..
           _ ≤ L + L * ((L + 1) ^ (k + 1)) :=
             Nat.add_le_add (hL b hb) (hcard.trans (Nat.mul_le_mul_right _ (hL b hb)))
           _ ≤ (L + 1) ^ (k + 1) + L * ((L + 1) ^ (k + 1)) :=
             Nat.add_le_add_right ((Nat.le_succ L).trans (Nat.le_pow (by omega))) _
           _ = (L + 1) ^ (k + 1 + 1) := by rw [pow_succ]; ring
    · rintro ⟨E, hE, hhit⟩
      obtain ⟨x, hxE, hxb⟩ := hhit b hb Finset.subset_union_left
      let y : b := ⟨x, hxb⟩
      apply hn y
      refine ⟨E.erase x, ?_, ?_⟩
      · have := Finset.card_erase_add_one hxE
        omega
      · intro d hd hds
        obtain ⟨q, hq, hqd⟩ := hhit d hd.1 (hds.trans (hsub y))
        have hx : x ∉ d := hd.2
        exact ⟨q, Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hqd), hq⟩, hqd⟩

/-- Local transversal theorem for uniformly finite hyperedges. -/
theorem transversal_of_bounded_local {α : Type*} (F : Set (Finset α)) (L k : ℕ)
    (hL : ∀ b ∈ F, b.card ≤ L)
    (hloc : ∀ s : Finset α, s.card ≤ (L+1)^(k+1) →
      ∃ E : Finset α, E.card ≤ k ∧ ∀ b ∈ F, b ⊆ s → ∃ x ∈ E, x ∈ b) :
    ∃ E : Finset α, E.card ≤ k ∧ ∀ b ∈ F, ∃ x ∈ E, x ∈ b := by
  by_contra h
  obtain ⟨s, hs, hn⟩ := noTransversal_witness F L k hL h
  exact hn (hloc s hs)

end Erdos74
