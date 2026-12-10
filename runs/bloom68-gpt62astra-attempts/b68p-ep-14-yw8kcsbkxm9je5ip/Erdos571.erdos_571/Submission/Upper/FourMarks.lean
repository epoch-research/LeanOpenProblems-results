import Submission.Upper.FourBasic

/-! One uniformly chosen subset per center. Double counting the product
space gives one simultaneous assignment; lists at different centers are
not required to have disjoint underlying names. -/

namespace Erdos571.Local.Four
open Finset Pool

variable {I V : Type}

private lemma choose_ratio {n m k g : ℕ} (size : n ≤ k*m) (room : 2*g ≤ m) :
    n.choose g ≤ (2*k)^g * m.choose g := by
  have bound (j : ℕ) (hj : j ≤ g) : n.descFactorial j ≤ (2*k)^j * m.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step : n-j ≤ (2*k)*(m-j) := (Nat.sub_le ..).trans (size.trans (by
        calc k*m ≤ k*(2*(m-j)) := Nat.mul_le_mul_left _ (by omega)
             _ = _ := by ring))
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      exact (Nat.mul_le_mul step (ih (by omega))).trans_eq (by ring)
  have h := bound g le_rfl
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left (h.trans_eq (by ac_rfl)) (Nat.factorial_pos _)

/-- Retain a `1 / ((2k)^g)^2` fraction of arbitrary ordered doubles. Both
marks are tested on the *same* assignment. Unused centers can have empty
lists even in a very non-regular host. -/
theorem common_marks [Fintype V] (H : Finset I) (N : V → Finset V) (w u : I → V)
    (P R : I → Finset V) {g k : ℕ} (diff : ∀ e ∈ H, w e ≠ u e)
    (left : ∀ e ∈ H, P e ⊆ N (w e) ∧ (N (w e)).card ≤ k*(P e).card ∧ 2*g ≤ (P e).card)
    (right : ∀ e ∈ H, R e ⊆ N (u e) ∧ (N (u e)).card ≤ k*(R e).card ∧ 2*g ≤ (R e).card) :
    ∃ A : V → Finset V, (∀ z, A z ⊆ N z) ∧ ∃ F ⊆ H, H.card ≤ ((2*k)^g)^2 * F.card ∧
      ∀ e ∈ F, (A (w e)).card = g ∧ A (w e) ⊆ P e ∧ (A (u e)).card = g ∧ A (u e) ⊆ R e := by
  classical
  let opts (z : V) := if g ≤ (N z).card then (N z).powersetCard g else {∅}
  let Ω := Fintype.piFinset opts
  have pos : Ω.Nonempty := Fintype.piFinset_nonempty.mpr (fun z ↦ by
    dsimp [opts]; split_ifs with h; exact powersetCard_nonempty.mpr h; simp)
  let mark (e : I) (f : V → Finset V) := (f (w e)).card = g ∧ f (w e) ⊆ P e ∧ (f (u e)).card = g ∧ f (u e) ⊆ R e
  let c := (2*k)^g
  have per (e : I) (he : e ∈ H) : Ω.card ≤ c^2 * (nbr Ω mark e).card := by
    have ne := diff e he
    have hl := left e he; have hr := right e he
    have wl : g ≤ (N (w e)).card := (show g ≤ (P e).card by omega).trans (card_le_card hl.1)
    have ur : g ≤ (N (u e)).card := (show g ≤ (R e).card by omega).trans (card_le_card hr.1)
    let opt (z : V) := if z = w e then (P e).powersetCard g else if z = u e then (R e).powersetCard g else opts z
    let price (z : V) := (if z = w e then c else 1)*(if z = u e then c else 1)
    have small (z : V) : opt z ⊆ opts z := by
      dsimp [opt]; split_ifs with h l
      · subst z; simpa [opts,wl] using powersetCard_mono (n := g) hl.1
      · subst z; simpa [opts,ur] using powersetCard_mono (n := g) hr.1
      · rfl
    have sub : Fintype.piFinset opt ⊆ nbr Ω mark e := by
      intro f hf; have inc := Fintype.mem_piFinset.mp hf
      have p : f (w e) ∈ (P e).powersetCard g := by simpa [opt] using inc (w e)
      have r : f (u e) ∈ (R e).powersetCard g := by simpa [opt,ne.symm] using inc (u e)
      exact mem_nbr.mpr ⟨Fintype.mem_piFinset.mpr (fun z ↦ small z (inc z)),(mem_powersetCard.mp p).2,
        (mem_powersetCard.mp p).1,(mem_powersetCard.mp r).2,(mem_powersetCard.mp r).1⟩
    have count (z : V) : (opts z).card ≤ price z * (opt z).card := by
      rcases eq_or_ne z (w e) with rfl | hn
      · simpa [opts,opt,price,wl,ne,c] using choose_ratio hl.2.1 hl.2.2
      rcases eq_or_ne z (u e) with rfl | hm
      · simpa [opts,opt,price,ur,hn,c] using choose_ratio hr.2.1 hr.2.2
      · simp [opt,price,hn,hm]
    have n := prod_le_prod' (s := univ) (fun z _ ↦ count z)
    have cost : ∏ z, price z = c^2 := by simp only [price,prod_mul_distrib,Fintype.prod_ite_eq',pow_two]
    rw [prod_mul_distrib,cost] at n
    exact (Fintype.card_piFinset opts).le.trans <| n.trans <| Nat.mul_le_mul_left _ ((Fintype.card_piFinset opt).ge.trans (card_le_card sub))
  let hits (f : V → Finset V) := nbr H (Function.swap mark) f
  obtain ⟨f,hf,best⟩ := Ω.exists_max_image (fun f ↦ (hits f).card) pos
  have all := sum_le_sum per
  rw [← mul_sum, sum_swap] at all
  have mx := sum_le_sum best
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at all mx
  have bd : H.card ≤ c^2*(hits f).card := Nat.le_of_mul_le_mul_right
    ((all.trans (Nat.mul_le_mul_left _ mx)).trans_eq (by dsimp only [hits]; ring)) (card_pos.mpr pos)
  refine ⟨f,?_,hits f,(fun _ he ↦ (mem_nbr.mp he).1),bd,fun _ he ↦ (mem_nbr.mp he).2⟩
  intro z; have hz := Fintype.mem_piFinset.mp hf z
  by_cases h : g ≤ (N z).card
  · exact (mem_powersetCard.mp (by simpa [opts,h] using hz)).1
  · have eq : f z = ∅ := by simpa [opts,h] using hz
    simp [eq]

end Erdos571.Local.Four
