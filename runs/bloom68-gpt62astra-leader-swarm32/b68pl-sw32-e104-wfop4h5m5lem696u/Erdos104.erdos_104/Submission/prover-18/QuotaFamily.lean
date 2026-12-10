import Submission.AdditiveQuota

/-! # Hereditary monotone three-slope envelope -/

namespace Erdos104.AdditiveFrames
open Finset SmallChildren ModalExtraction
variable {A B C E : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem Caps.mono {P : Roster A B C E} {d : ℕ} (h : Caps P d) {S : Finset E} (hs : S⊆P.M) :
    Caps (P.sub S) d :=
  ⟨fun i j => (card_le_card (filter_subset_filter _ hs)).trans (h.ab i j),
   fun i j => (card_le_card (filter_subset_filter _ hs)).trans (h.ac i j),
   fun i j => (card_le_card (filter_subset_filter _ hs)).trans (h.bc i j)⟩

private lemma envelope {T : Type*} (n m : T→ℕ) (d : ℕ) (bnd : ∀t, m t≤d*(n t)^2)
    (h : ∀j : ℕ, ∃N:ℕ,∀t k, N≤k → n t≤k → j*m t ≤ k^2) :
    ∃ Q : ℕ→ℕ, Monotone Q ∧ (∀ j, ∃N:ℕ, ∀k, N<k → j*Q k≤k^2) ∧ ∀t k, n t≤k → m t≤Q k := by
  classical
  let S (k : ℕ) : Set ℕ := {r | r=0 ∨ ∃t, n t≤k ∧ m t=r}
  have hne (k) : (S k).Nonempty := ⟨0,Or.inl rfl⟩
  have hb (k) : BddAbove (S k) := by
    refine ⟨d*k^2,?_⟩; rintro x (rfl|⟨t,ht,rfl⟩)
    · omega
    · apply (bnd t).trans; gcongr
  refine ⟨fun k => sSup (S k),fun l k hle => csSup_le_csSup (hb k) (hne l) ?_,?_,?_⟩
  · rintro x (rfl|⟨t,ht,rfl⟩); exact Or.inl rfl; exact Or.inr ⟨t,ht.trans hle,rfl⟩
  · intro j; obtain ⟨N,hN⟩ := h j; refine ⟨N,fun k hk => ?_⟩
    rcases Nat.sSup_mem (hne k) (hb k) with hz|⟨t,ht,hm⟩
    · simp [hz]
    · change j*sSup (S k)≤k^2; rw [← hm]; exact hN t k hk.le ht
  · intro t k h; exact le_csSup (hb k) (Or.inr ⟨t,h,rfl⟩)

/-- All nonempty occupied position children are actual masks of the supplied roster.
Closure in `quota` is therefore automatic under any hereditary eligibility test (e.g.,
fixed two nonvertical slopes); empty masks are handled too. -/
theorem hereditary {T : Type*} {A B C E : T→Type*}
    [∀t, DecidableEq (A t)] [∀t, DecidableEq (B t)] [∀t, DecidableEq (C t)]
    (P : ∀t, Roster (A t) (B t) (C t) (E t)) {d : ℕ} (hd : 0<d) (hc : ∀t,Caps (P t) d)
    (ok : ∀t, Finset (E t) → Prop) (down : ∀t S, ok t S → ∀U⊆S, ok t U)
    (atlas : ∀j : ℕ, ∃N:ℕ, ∀t S, S⊆(P t).M → ok t S → 1<S.card → N ≤ size ((P t).sub S) →
      ∃ D : Chart ((P t).sub S), D.split ((P t).sub S) ∧ ((P t).sub S).rep D.x D.y D.z j (size ((P t).sub S))) :
    ∃ Q : ℕ→ℕ, Monotone Q ∧ (∀ j,∃N:ℕ, ∀k, N<k → j*Q k≤k^2) ∧
      ∀ t S, S⊆(P t).M → ok t S → ∀n, size ((P t).sub S) ≤ n → S.card ≤ Q n := by
  classical
  let I := Σ t, {S : Finset (E t) // S⊆(P t).M ∧ S.Nonempty ∧ ok t S}
  let F (i : I) := (P i.1).sub i.2.1
  have ne (i : I) : (F i).M.Nonempty := i.2.2.2.1
  have cp (i : I) : Caps (F i) d := (hc i.1).mono i.2.2.1
  have upper (i : I) : (F i).M.card ≤ d*(size (F i))^2 := by
    have hcap := (profile_cap (F i) (cp i) (ne i)).1
    change ((F i).M.card:ℝ) ≤ (d:ℝ)*(F i).Aset.card*(F i).Bset.card at hcap
    have hnat : (F i).M.card ≤ d*(F i).Aset.card*(F i).Bset.card := by exact_mod_cast hcap
    apply hnat.trans; rw [sq,← mul_assoc]; gcongr <;> first | exact (le_size (F i)).1 | exact (le_size (F i)).2.1
  have aux := quota F ne hd cp (fun j => by
    obtain ⟨N,hN⟩ := atlas j; refine ⟨N,?_⟩
    intro i hi hsize
    obtain ⟨D,hd,hr⟩ := hN _ _ i.2.2.1 i.2.2.2.2 hi hsize
    refine ⟨D,hd,hr,?_⟩; intro v
    have hs : D.rows (F i) v ⊆ i.2.1 := filter_subset ..
    exact ⟨⟨i.1,⟨D.rows (F i) v,hs.trans i.2.2.1,D.child_nonempty (F i) v,down _ _ i.2.2.2.2 _ hs⟩⟩,rfl⟩)
  obtain ⟨Q,hQ,hf,he⟩ := envelope (fun i => size (F i)) (fun i => (F i).M.card) d upper aux
  refine ⟨Q,hQ,hf,?_⟩; intro t S hs ho n hN
  by_cases hn : S.Nonempty
  · exact he ⟨t,⟨S,hs,hn,ho⟩⟩ n hN
  · simp [not_nonempty_iff_eq_empty.mp hn]
end Erdos104.AdditiveFrames
