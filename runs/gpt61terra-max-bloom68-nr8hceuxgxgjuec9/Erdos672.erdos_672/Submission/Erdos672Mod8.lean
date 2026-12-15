import Submission.Erdos672Partial

/-!
# A modulo-eight obstruction for lengths two modulo four

If a positive primitive progression has length `2 mod 4` and its product is
an even power, its even step is divisible by eight. This is a partial case,
not a proof of the unrestricted Erdős 672 conjecture.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672Mod8

private theorem four_block (a b : ZMod 8) (ha : a.val % 2 = 1)
    (hb : b.val % 2 = 0) : a*(a+b)*(a+2*b)*(a+3*b)=1 := by
  have h : ∀ a b : ZMod 8, a.val % 2 = 1 → b.val % 2 = 0 →
      a*(a+b)*(a+2*b)*(a+3*b)=1 := by decide
  exact h a b ha hb

private theorem four_step (b : ZMod 8) (hb : b.val % 2 = 0) : 4*b=0 := by
  have h : ∀ b : ZMod 8, b.val % 2 = 0 → 4*b=0 := by decide
  exact h b hb

private theorem pair_square (a b z : ZMod 8) (ha : a.val % 2 = 1)
    (hb : b.val % 2 = 0) (h : a*(a+b)=z^2) : b=0 := by
  have hall : ∀ a b z : ZMod 8, a.val % 2 = 1 → b.val % 2 = 0 →
      a*(a+b)=z^2 → b=0 := by decide
  exact hall a b z ha hb h

private theorem four_blocks (a b : ZMod 8) (ha : a.val % 2 = 1)
    (hb : b.val % 2 = 0) (t : ℕ) :
    (∏ i ∈ Finset.range (4*t), (a+(i : ZMod 8)*b)) = 1 := by
  have h4 : (4 : ZMod 8)*b=0 := four_step b hb
  induction t with
  | zero => simp
  | succ t ih =>
    have heq : 4*(t+1) = 4*t+4 := by omega
    rw [heq, Finset.prod_range_add]
    rw [ih, one_mul]
    have hs (i : ℕ) : a+((4*t+i : ℕ) : ZMod 8)*b = a+(i : ZMod 8)*b := by
      push_cast
      calc
        a+(4*(t : ZMod 8)+(i : ZMod 8))*b =
            a+(t : ZMod 8)*(4*b)+(i : ZMod 8)*b := by ring
        _ = a+(i : ZMod 8)*b := by rw [h4]; ring
    simp_rw [hs]
    simpa [Finset.prod_range_succ] using four_block a b ha hb


private theorem one_square (a z : ZMod 8) (ha : a.val % 2 = 1)
    (h : a=z^2) : a=1 := by
  have hall : ∀ a z : ZMod 8, a.val % 2 = 1 → a=z^2 → a=1 := by decide
  exact hall a z ha h

private theorem triple_square (a b z : ZMod 8) (ha : a.val % 2 = 1)
    (hb : b.val % 2 = 0) (h : a*(a+b)*(a+2*b)=z^2) : a+3*b=1 := by
  have hall : ∀ a b z : ZMod 8, a.val % 2 = 1 → b.val % 2 = 0 →
      a*(a+b)*(a+2*b)=z^2 → a+3*b=1 := by decide
  exact hall a b z ha hb h

private theorem periodic_product (a b : ZMod 8) (ha : a.val % 2 = 1)
    (hb : b.val % 2 = 0) (k : ℕ) :
    (∏ i ∈ Finset.range k, (a+(i : ZMod 8)*b)) =
      ∏ i ∈ Finset.range (k%4), (a+(i : ZMod 8)*b) := by
  have hk : k = 4*(k/4)+k%4 := by have h := Nat.mod_add_div k 4; omega
  conv_lhs => rw [hk]
  rw [Finset.prod_range_add, four_blocks a b ha hb, one_mul]
  have h4 : (4 : ZMod 8)*b=0 := four_step b hb
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  calc
    a+(4*((k/4 : ℕ) : ZMod 8)+(i : ZMod 8))*b =
        a+((k/4 : ℕ) : ZMod 8)*(4*b)+(i : ZMod 8)*b := by ring
    _ = a+(i : ZMod 8)*b := by rw [h4]; ring

/-- A square product at a length congruent to 2 modulo 4, with odd start
and even step, forces the step to be divisible by 8. -/
theorem eight_dvd_step_of_square {k n d q : ℕ}
    (hk : k % 4 = 2) (hn : n % 2 = 1) (hd : d % 2 = 0)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^2) : 8 ∣ d := by
  let a : ZMod 8 := n
  let b : ZMod 8 := d
  have ha : a.val % 2 = 1 := by
    dsimp [a]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
    exact hn
  have hb : b.val % 2 = 0 := by
    dsimp [b]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd d (by decide : 2 ∣ 8)]
    exact hd
  have hk' : k = 4*(k/4)+2 := by have h := Nat.mod_add_div k 4; omega
  have hp' : (∏ i ∈ Finset.range k, (a+(i : ZMod 8)*b)) = (q : ZMod 8)^2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 8)) hp
    simpa [a,b, Nat.cast_prod] using h
  rw [hk', Finset.prod_range_add, four_blocks a b ha hb, one_mul] at hp'
  have h4 : (4 : ZMod 8)*b=0 := four_step b hb
  have hs (i : ℕ) : a+((4*(k/4)+i : ℕ) : ZMod 8)*b = a+(i : ZMod 8)*b := by
    push_cast
    calc
      a+(4*((k/4 : ℕ) : ZMod 8)+(i : ZMod 8))*b =
          a+((k/4 : ℕ) : ZMod 8)*(4*b)+(i : ZMod 8)*b := by ring
      _ = a+(i : ZMod 8)*b := by rw [h4]; ring
  simp_rw [hs] at hp'
  have hpair : a*(a+b)=(q : ZMod 8)^2 := by
    simpa [Finset.prod_range_succ] using hp'
  have : b=0 := pair_square a b (q : ZMod 8) ha hb hpair
  exact (ZMod.natCast_eq_zero_iff d 8).mp this


/-- The complete nontrivial modulo-eight restrictions on an odd-start,
even-step square-product progression, separated by the length modulo four. -/
theorem residue_constraints_of_square {k n d q : ℕ}
    (hn : n % 2 = 1) (hd : d % 2 = 0)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^2) :
    (k%4=1 → n%8=1) ∧ (k%4=2 → 8∣d) ∧
      (k%4=3 → (n+3*d)%8=1) := by
  let a : ZMod 8 := n
  let b : ZMod 8 := d
  have ha : a.val % 2 = 1 := by
    dsimp [a]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
    exact hn
  have hb : b.val % 2 = 0 := by
    dsimp [b]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd d (by decide : 2 ∣ 8)]
    exact hd
  have hp' : (∏ i ∈ Finset.range k, (a+(i : ZMod 8)*b)) = (q : ZMod 8)^2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 8)) hp
    simpa [a,b, Nat.cast_prod] using h
  rw [periodic_product a b ha hb] at hp'
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [hk] at hp'
    have hsingle : a=(q : ZMod 8)^2 := by simpa [Finset.prod_range_succ] using hp'
    have hresult := congrArg ZMod.val (one_square a (q : ZMod 8) ha hsingle)
    change (n : ZMod 8).val = (1 : ZMod 8).val at hresult
    rw [ZMod.val_natCast, show (1 : ZMod 8).val = 1 by decide] at hresult
    exact hresult
  · intro hk
    exact eight_dvd_step_of_square hk hn hd hp
  · intro hk
    rw [hk] at hp'
    have htriple : a*(a+b)*(a+2*b)=(q : ZMod 8)^2 := by
      simpa [Finset.prod_range_succ] using hp'
    have hresult : ((n+3*d : ℕ) : ZMod 8)=1 := by
      simpa [a,b, Nat.cast_add, Nat.cast_mul] using triple_square a b (q : ZMod 8) ha hb htriple
    have hv := congrArg ZMod.val hresult
    change ((n+3*d : ℕ) : ZMod 8).val = (1 : ZMod 8).val at hv
    rw [ZMod.val_natCast, show (1 : ZMod 8).val = 1 by decide] at hv
    exact hv

/-- For a primitive progression, parity of the step determines parity of the
start. -/
theorem eight_dvd_step_of_primitive_even_power {k n d q l : ℕ}
    (hk : k % 4 = 2) (hc : n.gcd d = 1) (hd : d % 2 = 0)
    (hl : 2 ∣ l) (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) : 8 ∣ d := by
  have hn : n % 2 = 1 := by
    have hnot : ¬ 2 ∣ n := by
      intro hn2
      have h : 2 ∣ Nat.gcd n d := Nat.dvd_gcd hn2 (Nat.dvd_of_mod_eq_zero hd)
      rw [hc] at h
      omega
    have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
    by_contra hne
    have heq : n % 2 = 0 := by omega
    exact hnot (Nat.dvd_of_mod_eq_zero heq)
  obtain ⟨t, ht⟩ := hl
  apply eight_dvd_step_of_square hk hn hd
  rw [ht] at hp
  simpa [pow_mul, Nat.mul_comm] using hp


/-- The same three congruence restrictions for an even power in a primitive
progression. -/
theorem residue_constraints_of_primitive_even_power {k n d q l : ℕ}
    (hc : n.gcd d = 1) (hd : d % 2 = 0) (hl : 2∣l)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    (k%4=1 → n%8=1) ∧ (k%4=2 → 8∣d) ∧
      (k%4=3 → (n+3*d)%8=1) := by
  have hn : n % 2 = 1 := by
    have hnot : ¬ 2 ∣ n := by
      intro hn2
      have h : 2 ∣ Nat.gcd n d := Nat.dvd_gcd hn2 (Nat.dvd_of_mod_eq_zero hd)
      rw [hc] at h
      omega
    have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
    by_contra hne
    have heq : n % 2 = 0 := by omega
    exact hnot (Nat.dvd_of_mod_eq_zero heq)
  obtain ⟨t, ht⟩ := hl
  apply residue_constraints_of_square hn hd
  rw [ht] at hp
  simpa [pow_mul, Nat.mul_comm] using hp


/-- Contrapositive of all three residue restrictions, valid for every
primitive even-step progression and every even exponent. -/
theorem range_ne_even_power_by_residues {k n d l : ℕ}
    (hc : n.gcd d = 1) (hd : d % 2 = 0) (hl : 2∣l)
    (hbad : (k%4=1 ∧ n%8≠1) ∨ (k%4=2 ∧ ¬8∣d) ∨
      (k%4=3 ∧ (n+3*d)%8≠1)) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  intro hp
  obtain ⟨h1,h2,h3⟩ := residue_constraints_of_primitive_even_power hc hd hl hp
  rcases hbad with ⟨hk,hn⟩ | ⟨hk,hd8⟩ | ⟨hk,hn⟩
  · exact hn (h1 hk)
  · exact hd8 (h2 hk)
  · exact hn (h3 hk)

/-- Exclusion in the range-product form. -/
theorem range_ne_even_power {k n d l : ℕ}
    (hk : k % 4 = 2) (hc : n.gcd d = 1) (hd : d % 2 = 0)
    (hd8 : ¬ 8 ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  intro hp
  exact hd8 (eight_dvd_step_of_primitive_even_power hk hc hd hl hp)


/-- The obstruction in the finite-set language of the specification. -/
theorem finset_ne_even_power {s : Finset ℕ} {k n d l : ℕ}
    (hpos : 0 < d) (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d)
    (hk : k % 4 = 2) (hc : n.gcd d = 1) (hd : d % 2 = 0)
    (hd8 : ¬ 8 ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q^l := by
  rw [Erdos672Partial.finset_product_eq_range hpos hap]
  exact range_ne_even_power hk hc hd hd8 hl q

/-- Union with the existing length-four, height, and primorial-step cases. -/
theorem range_ne_even_power_combined {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hc : n.gcd d = 1)
    (hl : 2 ∣ l)
    (hregion : k = 4 ∨ (k-1)^2*d^2 ≤ 4*n ∨ primorial (k-1) ∣ d ∨
      (k % 4 = 2 ∧ d % 2 = 0 ∧ ¬ 8 ∣ d)) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  rcases hregion with hfour | hheight | hprim | ⟨hmod,heven,hnot⟩
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inl hfour) q
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inr (Or.inl hheight)) q
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inr (Or.inr hprim)) q
  · exact range_ne_even_power hmod hc heven hnot hl q

/-- The combined result for the actual finite-set AP predicate. -/
theorem finset_ne_even_power_combined {s : Finset ℕ} {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hc : n.gcd d = 1)
    (hl : 2 ∣ l) (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d)
    (hregion : k = 4 ∨ (k-1)^2*d^2 ≤ 4*n ∨ primorial (k-1) ∣ d ∨
      (k % 4 = 2 ∧ d % 2 = 0 ∧ ¬ 8 ∣ d)) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q^l := by
  rw [Erdos672Partial.finset_product_eq_range hd hap]
  exact range_ne_even_power_combined hk hn hd hc hl hregion q


/-- A strengthened union including all three nontrivial length residues. -/
theorem range_ne_even_power_all_cases {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hc : n.gcd d = 1)
    (hl : 2 ∣ l)
    (hregion : k = 4 ∨ (k-1)^2*d^2 ≤ 4*n ∨ primorial (k-1) ∣ d ∨
      (d%2=0 ∧ ((k%4=1 ∧ n%8≠1) ∨ (k%4=2 ∧ ¬8∣d) ∨
        (k%4=3 ∧ (n+3*d)%8≠1)))) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  rcases hregion with hfour | hheight | hprim | ⟨heven,hbad⟩
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inl hfour) q
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inr (Or.inl hheight)) q
  · exact Erdos672Partial.range_ne_even_pow hk hl hn hd hc (Or.inr (Or.inr hprim)) q
  · exact range_ne_even_power_by_residues hc heven hl hbad q

/-- The strengthened result in the specification's finite-set language. -/
theorem finset_ne_even_power_all_cases {s : Finset ℕ} {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hc : n.gcd d = 1)
    (hl : 2 ∣ l) (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d)
    (hregion : k = 4 ∨ (k-1)^2*d^2 ≤ 4*n ∨ primorial (k-1) ∣ d ∨
      (d%2=0 ∧ ((k%4=1 ∧ n%8≠1) ∨ (k%4=2 ∧ ¬8∣d) ∨
        (k%4=3 ∧ (n+3*d)%8≠1)))) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q^l := by
  rw [Erdos672Partial.finset_product_eq_range hd hap]
  exact range_ne_even_power_all_cases hk hn hd hc hl hregion q

/-- A concrete progression covered by the new residue criterion but not by
the previous length-four, height, or primorial alternatives. -/
theorem new_region_example :
    Nat.gcd 5 6 = 1 ∧ ¬ ((6:ℕ)=4 ∨ (6-1)^2*6^2 ≤ 4*5 ∨ primorial (6-1) ∣ 6) ∧
      (6:ℕ)%4=2 ∧ (6:ℕ)%2=0 ∧ ¬ 8∣(6:ℕ) := by decide

#print axioms residue_constraints_of_square
#print axioms residue_constraints_of_primitive_even_power
#print axioms eight_dvd_step_of_square
#print axioms eight_dvd_step_of_primitive_even_power
#print axioms range_ne_even_power_by_residues
#print axioms range_ne_even_power_all_cases
#print axioms finset_ne_even_power_all_cases
#print axioms new_region_example
#print axioms range_ne_even_power
#print axioms finset_ne_even_power
#print axioms range_ne_even_power_combined
#print axioms finset_ne_even_power_combined
end Erdos672Mod8
