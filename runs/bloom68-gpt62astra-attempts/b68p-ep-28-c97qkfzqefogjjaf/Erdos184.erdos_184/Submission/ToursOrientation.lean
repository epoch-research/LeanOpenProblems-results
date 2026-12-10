import Submission.Basic

/-! # Orienting two matchings of the same finite set -/

namespace EG.Tours

/-- The union of two fixed-point-free matchings can be two-coloured, with each
matching changing colour. The two directions around an alternating circuit
are distinct orbits of the product permutation. -/
private theorem colour_matchings {D : Type*} [Finite D] (a b : Equiv.Perm D)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hna : ∀ d, a d ≠ d) (hnb : ∀ d, b d ≠ d) :
    ∃ C : D → Prop, (∀ d, C (a d) ↔ ¬ C d) ∧ (∀ d, C (b d) ↔ ¬ C d) := by
  classical
  let p := a * b
  have hpow (n : ℕ) : ∀ d, (p ^ n) d ≠ a d := by
    induction n using Nat.twoStepInduction with
    | zero => intro d; simpa using (hna d).symm
    | one => intro d; simpa [p, Equiv.Perm.mul_apply] using hnb d
    | more n ih _ =>
      intro d h
      apply ih (p d)
      apply p.injective
      calc
        p ((p ^ n) (p d)) = (p ^ (n + 2)) d := by
          rw [pow_succ' p (n+1), pow_succ p n]
          rfl
        _ = a d := h
        _ = p (a (p d)) := by simp [p, Equiv.Perm.mul_apply, ha _, hb _]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : D → Q := Quotient.mk _
  obtain ⟨m, ⟨rank⟩⟩ := Finite.exists_equiv_fin Q
  have hne (d : D) : rank (q d) ≠ rank (q (a d)) := by
    intro h
    have hs : p.SameCycle d (a d) := Quotient.exact (rank.injective h : q d = q (a d))
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    exact hpow n d hn
  have hq (d : D) : q (p d) = q d :=
    Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left : p.SameCycle (p d) d)
  refine ⟨fun d => rank (q d) < rank (q (a d)), ?_, ?_⟩
  · intro d
    change rank (q (a d)) < rank (q (a (a d))) ↔ _
    rw [ha]
    exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hne d).symm⟩
  · intro d
    have hq' : q (a d) = q (b d) := by simpa [p, Equiv.Perm.mul_apply, hb _] using hq (b d)
    change rank (q (b d)) < rank (q (p d)) ↔ _
    rw [hq, ← hq']
    exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hne d).symm⟩

/-- One Boolean slot at each pair is outgoing. Traversing an edge in that
direction takes it to the incoming slot at another pair, and this arrival
map is itself a permutation of the pairs. -/
theorem orient_pairs {I : Type*} [Finite I] (r : I × Bool → I × Bool)
    (hr : Function.Involutive r) (hn : ∀ d, r d ≠ d) :
    ∃ (out : I → Bool) (arrive : Equiv.Perm I),
      ∀ i, r (i, out i) = (arrive i, !out (arrive i)) := by
  classical
  let m : I × Bool → I × Bool := fun (i,b) => (i, !b)
  have hm : Function.Involutive m := by rintro ⟨i,b⟩; simp [m]
  obtain ⟨C, hR, hM⟩ := colour_matchings (hr.toPerm r) (hm.toPerm m) hr hm hn
    (by rintro ⟨i,b⟩; cases b <;> simp [Function.Involutive.toPerm, m])
  change ∀ d, C (r d) ↔ ¬ C d at hR
  change ∀ d, C (m d) ↔ ¬ C d at hM
  let out (i : I) := decide (C (i, true))
  have hc (i : I) (b : Bool) : C (i,b) ↔ b = out i := by
    have h : C (i,false) ↔ ¬ C (i,true) := hM (i,true)
    cases b <;> simp [out, h]
  let g (i : I) := (r (i, out i)).1
  have hg (i : I) : r (i, out i) = (g i, !out (g i)) := by
    generalize h : r (i, out i) = d
    obtain ⟨j,b⟩ := d
    have hnot : ¬ C (j,b) := fun ht => (hR _).1 (by simpa only [h] using ht : C (r (i, out i))) ((hc _ _).2 rfl)
    have hne : b ≠ out j := mt (hc j b).2 hnot
    have hb : b = !out j := Bool.eq_not_of_ne hne
    simp [g, h, hb]
  have hinj : Function.Injective g := by
    intro i j h
    have heq : r (i, out i) = r (j, out j) := by rw [hg, hg, h]
    exact congrArg Prod.fst (hr.injective heq)
  exact ⟨out, Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩, hg⟩

end EG.Tours
