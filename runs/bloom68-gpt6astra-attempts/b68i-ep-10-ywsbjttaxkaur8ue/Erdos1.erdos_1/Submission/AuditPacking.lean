import Submission.AuditStates
import Submission.AuditRecurrence

/-!
Integration of the finite start/edge states with the all-depth algebra.
The final theorem below concerns the raw cyclic packing only, not the integer
lift or the Erdős disproof.
-/

namespace Audit4c

@[simp] theorem aCount_card (t : ℕ) : aCount t = (Fintype.card (Bits t) : ℤ) := by
  induction t with
  | zero => simp [Bits]
  | succ t ih =>
    rw [aCount_succ, bits_card_succ]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ih]
    ring

@[simp] theorem cCount_card (t : ℕ) : cCount t = (Fintype.card (Edges t) : ℤ) := by
  induction t with
  | zero => simp [Edges]
  | succ t ih =>
    rw [cCount_succ, edges_card_succ]
    simp only [Nat.cast_add, Nat.cast_pow, aCount_card, ih]
    ring

@[simp] theorem bCount_card (t : ℕ) : bCount t = (Fintype.card (Starts t) : ℤ) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (state_card_partition t)
  simp only [Nat.cast_add] at h
  simp only [bCount, aCount_card, cCount_card]
  omega

def modulus (t : ℕ) := Fintype.card (Bits t ⊕ Starts t)

@[simp] theorem pCount_card (t : ℕ) : pCount t = (modulus t : ℤ) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (state_card_partition t)
  simp only [Nat.cast_add] at h
  simp only [pCount, aCount_card, cCount_card, modulus, Fintype.card_sum, Nat.cast_add]
  omega

theorem bCount_next (t : ℕ) :
    bCount (t+1) = aCount t*aCount t-cCount t*cCount t := by
  simp only [bCount, aCount_succ, cCount_succ]
  ring

theorem bCount_next_factor (t : ℕ) :
    bCount (t+1) = (aCount t+cCount t)*bCount t := by
  rw [bCount_next]
  dsimp [bCount]
  ring

def zeroBits : (t : ℕ) → Bits t
  | 0 => false
  | t+1 => (false,zeroBits t,zeroBits t)

instance bitsNonempty (t : ℕ) : Nonempty (Bits t) := ⟨zeroBits t⟩
instance modulusNonzero (t : ℕ) : NeZero (modulus t) :=
  ⟨Nat.ne_of_gt (Fintype.card_pos)⟩

theorem bits_card_mod_two (t : ℕ) : Fintype.card (Bits t) % 2 = 0 := by
  cases t with
  | zero => simp [Bits]
  | succ t => rw [bits_card_succ]; simp

theorem edges_card_mod_two (t : ℕ) : Fintype.card (Edges t) % 2 = 1 := by
  induction t with
  | zero => simp [Edges]
  | succ t ih =>
    rw [edges_card_succ]
    simp [pow_two, Nat.add_mod, Nat.mul_mod, bits_card_mod_two, ih]

theorem starts_card_mod_two (t : ℕ) : Fintype.card (Starts t) % 2 = 1 := by
  have h := congrArg (fun n : ℕ => n % 2) (state_card_partition t)
  rw [bits_card_mod_two, Nat.add_mod, edges_card_mod_two] at h
  omega

theorem modulus_odd (t : ℕ) : Odd (modulus t) := by
  rw [Nat.odd_iff]
  simp [modulus, Fintype.card_sum, Nat.add_mod, bits_card_mod_two, starts_card_mod_two]

theorem bits_card_coprime_of_odd (t p : ℕ) (hp : Odd p) :
    (Fintype.card (Bits t)).Coprime p := by
  induction t with
  | zero => simpa only [Bits, Fintype.card_bool] using hp.coprime_two_left
  | succ t ih =>
    rw [bits_card_succ]
    exact hp.coprime_two_left.mul_left (ih.pow_left 2)

theorem bits_card_coprime_modulus (t : ℕ) :
    (Fintype.card (Bits t)).Coprime (modulus t) :=
  bits_card_coprime_of_odd t (modulus t) (modulus_odd t)

/-- Raw subset sums, defined directly on the recursive binary states. -/
def rawValue : (t : ℕ) → Bits t → ℤ
  | 0, b => if b = true then 1 else 0
  | t+1, (b,x,y) => (if b = true then bCount (t+1) else 0) +
      2*cCount t*rawValue t x + 2*aCount t*rawValue t y

/-- Intended successors have exactly the raw root increment. -/
theorem rawValue_upper (t : ℕ) (e : Edges t) :
    rawValue t (upper t e) = rawValue t (lower t e) + bCount t := by
  induction t with
  | zero => cases e; simp [upper,lower,rawValue,bCount]
  | succ t ih =>
    cases e with
    | inl e => rcases e with ⟨x,y⟩; simp [upper,lower,rawValue]; ring
    | inr e =>
      rcases e with ⟨x,y⟩
      simp only [upper,lower,rawValue, Bool.false_eq_true, ↓reduceIte, zero_add, ih,
        bCount_next_factor]
      ring

section Sums
variable {R : Type*} [CommRing R]
variable (m : ℤ → R) (hm0 : m 0 = 1)
variable (hm : ∀ x y : ℤ, m (x+y) = m x*m y)

noncomputable def sumF (t : ℕ) (d : ℤ) : R := ∑ x : Bits t, m (d*rawValue t x)
noncomputable def sumI (t : ℕ) (d : ℤ) : R := ∑ e : Edges t, m (d*rawValue t (lower t e))
noncomputable def sumJ (t : ℕ) (d : ℤ) : R := ∑ s : Starts t, m (d*rawValue t (start t s))

include hm0 hm

lemma raw_monomial (t : ℕ) (d : ℤ) (b : Bool) (x y : Bits t) :
    m (d*rawValue (t+1) (b,x,y)) =
      (if b = true then m (d*bCount (t+1)) else 1) *
      m ((2*cCount t*d)*rawValue t x) * m ((2*aCount t*d)*rawValue t y) := by
  rw [show d*rawValue (t+1) (b,x,y) =
      (d*(if b = true then bCount (t+1) else 0) + (2*cCount t*d)*rawValue t x) +
        (2*aCount t*d)*rawValue t y by dsimp [rawValue]; ring, hm, hm]
  cases b <;> simp [hm0]

lemma sumF_succ (t : ℕ) (d : ℤ) :
    sumF m (t+1) d = (1+m (d*bCount (t+1))) *
      sumF m t (2*cCount t*d) * sumF m t (2*aCount t*d) := by
  classical
  unfold sumF
  change (∑ s : Bool × Bits t × Bits t, m (d*rawValue (t+1) s)) = _
  simp_rw [Fintype.sum_prod_type, raw_monomial m hm0 hm]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  ring

lemma sumI_succ (t : ℕ) (d : ℤ) :
    sumI m (t+1) d = sumF m t (2*cCount t*d)*sumF m t (2*aCount t*d) +
      m (d*bCount (t+1))*sumI m t (2*cCount t*d)*sumI m t (2*aCount t*d) := by
  classical
  unfold sumI sumF
  change (∑ e : (Bits t × Bits t) ⊕ (Edges t × Edges t),
    m (d*rawValue (t+1) (lower (t+1) e))) = _
  simp_rw [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, raw_monomial m hm0 hm]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]

/-- F and I really are finite positive counting sums, rather than formal
subtractions. Distinct states are counted with multiplicity after specialization. -/
theorem FI_as_sums (t : ℕ) (d : ℤ) :
    (FI m t d).1 = sumF m t d ∧ (FI m t d).2 = sumI m t d := by
  induction t generalizing d with
  | zero => simp [FI,sumF,sumI,Bits,Edges,rawValue,lower,hm0,add_comm]
  | succ t ih =>
    have hL := ih (2*cCount t*d)
    have hR := ih (2*aCount t*d)
    simp only [FI]
    rw [hL.1, hL.2, hR.1, hR.2, sumF_succ m hm0 hm, sumI_succ m hm0 hm, bCount_next]
    exact ⟨rfl,rfl⟩

omit hm0 in
/-- The start-state partition, not an assumed numeric intersection. -/
theorem sum_partition (t : ℕ) (d : ℤ) :
    sumF m t d = sumJ m t d + m (d*bCount t)*sumI m t d := by
  classical
  have hh := (statePartition t).sum_comp (fun s => m (d*rawValue t s))
  rw [Fintype.sum_sum_type] at hh
  change (∑ s : Starts t, m (d*rawValue t (start t s))) +
    (∑ e : Edges t, m (d*rawValue t (upper t e))) = sumF m t d at hh
  rw [← hh]
  unfold sumJ sumI
  simp_rw [rawValue_upper, mul_add, hm]
  rw [← Finset.sum_mul]
  ring

end Sums

section CyclicPacking

noncomputable def cyclicRaw (t : ℕ) : Bits t ⊕ Starts t → ZMod (modulus t) :=
  guardedValue t (fun s => (rawValue t s : ZMod (modulus t))) (bCount t)

/-- The entire all-depth guarded cyclic packing, without symbolic quotients.
The domain has exactly P states and the map is a genuine bijection. -/
theorem raw_guarded_bijection (t : ℕ) : Function.Bijective (cyclicRaw t) := by
  classical
  let m : ℤ → AddMonoidAlgebra ℤ (ZMod (modulus t)) :=
    fun z => AddMonoidAlgebra.single (z : ZMod (modulus t)) 1
  have hm0 : m 0 = 1 := by simp [m, AddMonoidAlgebra.one_def]
  have hm : ∀ x y : ℤ, m (x+y) = m x*m y := by
    intro x y
    simp [m, AddMonoidAlgebra.single_mul_single]
  have hfi := FI_as_sums m hm0 hm t 1
  have hp : (FI m t 1).1 = sumJ m t 1 + m (1*bCount t)*(FI m t 1).2 := by
    rw [hfi.1, hfi.2, one_mul]
    simpa only [one_mul] using sum_partition m hm t 1
  have hg : histogram (cyclicRaw t) = m (bCount t)*sumF m t 1 + sumJ m t 1 := by
    unfold histogram
    rw [Fintype.sum_sum_type]
    simp only [cyclicRaw, guardedValue, sumF, sumJ, one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _hx
    simp [m, AddMonoidAlgebra.single_mul_single, add_comm]
  have hP : m (pCount t) = 1 := by simp [m, pCount_card, AddMonoidAlgebra.one_def]
  have hid := FI_guarded m hm t 1 (sumJ m t 1) hp
  simp only [one_mul, hfi.1, hP, sub_self, zero_mul] at hid
  rw [← hg] at hid
  apply bijective_of_group_algebra (cyclicRaw t) (Fintype.card (Bits t))
    (bits_card_coprime_modulus t) rfl
  simpa only [m, aCount_card, Int.cast_natCast] using hid

/-- All raw binary states have different residues. -/
theorem raw_binary_cyclic_injective (t : ℕ) :
    Function.Injective (fun s : Bits t => (rawValue t s : ZMod (modulus t))) := by
  exact binary_injective_of_guarded t _ (bCount t) (raw_guarded_bijection t).1

/-- Every raw root adjacency modulo P is an intended successor edge.
This is stronger than merely checking a selected set of local patterns. -/
theorem raw_root_cyclic_adjacency (t : ℕ) (x y : Bits t)
    (hxy : (rawValue t y : ZMod (modulus t)) = (rawValue t x : ZMod (modulus t)) + bCount t) :
    ∃ e : Edges t, lower t e = x ∧ upper t e = y := by
  apply root_adjacency_of_guarded t (fun s => (rawValue t s : ZMod (modulus t)))
    (bCount t : ZMod (modulus t)) (raw_guarded_bijection t).1 _ x y hxy
  intro e
  simpa only [Int.cast_add] using
    congrArg (fun z : ℤ => (z : ZMod (modulus t))) (rawValue_upper t e)

/-- Rank-faithfulness, the property needed by guarded width composition. -/
theorem raw_root_cyclic_rank (t : ℕ) (x y : Bits t)
    (hxy : (rawValue t y : ZMod (modulus t)) = (rawValue t x : ZMod (modulus t)) + bCount t) :
    rank t y = rank t x + 1 := by
  obtain ⟨e,hx,hy⟩ := raw_root_cyclic_adjacency t x y hxy
  rw [← hx, ← hy]
  exact rank_upper t e

/-- Forward faithfulness transfers to any integer lift. No invertibility of
q is needed for this implication; equality is merely mapped into the cyclic code. -/
theorem lifted_binary_injective (t : ℕ) (v : Bits t → ℤ)
    (q : ZMod (modulus t))
    (hv : ∀ s, (rawValue t s : ZMod (modulus t)) = -q * (v s : ZMod (modulus t))) :
    Function.Injective v := by
  intro x y hxy
  apply raw_binary_cyclic_injective t
  change (rawValue t x : ZMod (modulus t)) = (rawValue t y : ZMod (modulus t))
  rw [hv x, hv y, hxy]

/-- The precise rank-faithfulness transfer needed by the later guard blocks. -/
theorem lifted_root_rank (t : ℕ) (v : Bits t → ℤ) (c : ℤ)
    (q : ZMod (modulus t))
    (hv : ∀ s, (rawValue t s : ZMod (modulus t)) = -q * (v s : ZMod (modulus t)))
    (hc : (bCount t : ZMod (modulus t)) = -q * (c : ZMod (modulus t)))
    (x y : Bits t) (hxy : v y = v x + c) : rank t y = rank t x + 1 := by
  apply raw_root_cyclic_rank t x y
  rw [hv x, hv y, hc, hxy, Int.cast_add, mul_add]

end CyclicPacking


end Audit4c
