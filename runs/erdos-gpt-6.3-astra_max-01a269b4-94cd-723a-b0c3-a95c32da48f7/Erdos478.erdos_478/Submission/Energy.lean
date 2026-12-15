import Submission.Sparse

/-!
# A power saving on pair collisions

For each value occurring at least `t` times, at least half of its occurrences have
a recurrence in the next `O(p/t)` positions. The short recurrence equations bound
the total number of these occurrences. Combining this with `sparse` near the
square-root scale gives an upper bound of order `p^(1499/1000)` for the sum of
squared multiplicities.
-/
namespace Erdos478
open Finset
variable {p t D Q B : ℕ}

/-- Positions labelled by a given residue. -/
def positions (p b : ℕ) := (Ico 1 p).filter fun n => value p n = b

def hits (p b : ℕ) := #(positions p b)

def large (p t : ℕ) := (range p).filter fun b => t ≤ hits p b

def mass (p t : ℕ) := ∑ b ∈ large p t, hits p b

def pairTail (p t : ℕ) := ∑ b ∈ large p t, hits p b ^ 2

def pairEnergy (p : ℕ) := ∑ b ∈ range p, hits p b ^ 2

lemma sum_hits (p : ℕ) (A : Finset ℕ) :
    ∑ b ∈ A, hits p b = #{n ∈ Ico 1 p | value p n ∈ A} :=
  sum_card_fiberwise_eq_card_filter _ _ _

lemma hits_le (p b : ℕ) : hits p b ≤ p :=
  (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)

lemma sum_hits_le (p : ℕ) (A : Finset ℕ) : ∑ b ∈ A, hits p b ≤ p := by
  rw [sum_hits]
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)

lemma cap_gap_field (K : Type*) [Field K] [CharP K p] (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    Cap (fun u => u < p ∧ value p (u+k) = value p u) k := by
  have hc : Cap (fun y : K => rise k y 1 = 1) k := fun S hs => rise_count hk 1 S hs
  refine Cap.inj (fun u : ℕ => (u:K)) hc ?_ ?_
  · rintro u ⟨hu,he⟩
    apply mul_left_cancel₀ (fac_ne_zero hp hu)
    rw [mul_one, ← fac_add, fac_mod (p := p), fac_mod (p := p) u, he]
  · exact fun _ _ hu hv => CharP.natCast_injOn_Iio K p
      (Set.mem_Iio.mpr hu.1) (Set.mem_Iio.mpr hv.1)

/-- The label returns within `D-1` steps. -/
def quick (p D u : ℕ) : Prop := ∃ k, k < D ∧ 0 < k ∧ value p (u+k) = value p u

lemma cap_quick (hp : p.Prime) (D : ℕ) : Cap (fun u => u < p ∧ quick p D u) (D*D) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := fun u k => u < p ∧ 0 < k ∧ value p (u+k) = value p u
  have hR : ∀ k, k < D → Cap (fun u => R u k) D := by
    intro k hk
    by_cases he : 0 < k
    · exact ((cap_gap_field (ZMod p) hp he).mono hk.le).of_imp fun u hu => ⟨hu.1,hu.2.2⟩
    · exact Cap.empty fun _ hu => he hu.2.1
  apply (Cap.witness (Cap.lt D) R hR).of_imp
  rintro u ⟨hu,k,hk,he,hr⟩
  exact ⟨k,hk,hu,he,hr⟩

lemma last_count {b : ℕ} (hD : 0 < D) (hq : p ≤ Q*D) :
    Cap (fun u => u ∈ positions p b ∧ ¬quick p D u) Q := by
  refine Cap.inj (fun u => u/D) (Cap.lt Q) ?_ ?_
  · intro u hu
    exact (Nat.div_lt_iff_lt_mul hD).mpr (((mem_Ico.mp (mem_filter.mp hu.1).1).2).trans_le hq)
  · have aux {u v} (hu : u ∈ positions p b ∧ ¬quick p D u)
        (hv : v ∈ positions p b ∧ ¬quick p D v) (e : u/D = v/D) (h : u < v) : False := by
      apply hu.2
      refine ⟨v-u,sub_lt_block hD e,Nat.sub_pos_of_lt h,?_⟩
      rw [Nat.add_sub_of_le h.le]
      exact (mem_filter.mp hv.1).2.trans (mem_filter.mp hu.1).2.symm
    intro u v hu hv e
    exact le_antisymm (le_of_not_gt (aux hv hu e.symm)) (le_of_not_gt (aux hu hv e))

lemma mass_gap (hp : p.Prime) (hD : 0 < D) (hq : p ≤ Q*D) (ht : 2*Q ≤ t) :
    mass p t ≤ 2 * (D*D) := by
  classical
  let U := (Ico 1 p).filter (quick p D)
  have hu : #U ≤ D*D := cap_quick hp D _ fun _ h =>
    ⟨(mem_Ico.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have he : ∀ b ∈ large p t, hits p b ≤ 2 * #{n ∈ U | value p n = b} := by
    intro b hb
    have h₁ := ht.trans (mem_filter.mp hb).2
    have h₂ := last_count (b := b) hD hq ((positions p b).filter fun n => ¬quick p D n)
      (fun n hn => mem_filter.mp hn)
    have h₃ := card_filter_add_card_filter_not (s := positions p b) (quick p D)
    have h₄ : U.filter (fun n => value p n = b) = (positions p b).filter (quick p D) := by
      ext n
      simp [U, positions, and_left_comm, and_comm]
    rw [h₄]
    unfold hits at h₁ ⊢
    omega
  calc
    _ ≤ ∑ b ∈ large p t, 2 * #{n ∈ U | value p n = b} := Finset.sum_le_sum he
    _ = 2 * #{n ∈ U | value p n ∈ large p t} := by
      rw [← Finset.mul_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le _ _).trans hu)

lemma large_empty (ht : p < t) : large p t = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun b hb => (mem_filter.mp hb).2.not_gt ((hits_le p b).trans_lt ht)

lemma mass_bound (hp : p.Prime) (ht : 2 ≤ t) : t^2 * mass p t ≤ 50*p^2 := by
  by_cases htp : p < t
  · simp [mass,large_empty htp]
  let D := 4*p/t+1
  have htD : 4*p < t*D := Nat.lt_mul_div_succ _ (by omega)
  have hD : 0 < D := Nat.succ_pos _
  have hq : p ≤ t/2*D := by nlinarith only [htD,Nat.mul_le_mul_right D (show t ≤ 4*(t/2) by omega)]
  have h₁ : t*D ≤ 5*p := by
    unfold D
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (4*p) t
    omega
  calc
    _ ≤ t^2 * (2*(D*D)) := Nat.mul_le_mul_left _ (mass_gap hp hD hq (by omega))
    _ = 2*(t*D)^2 := by ring
    _ ≤ 2*(5*p)^2 := by gcongr
    _ = _ := by ring

lemma tail_split (p t : ℕ) : pairTail p t ≤ 2*t * mass p t + pairTail p (2*t) := by
  have hs : large p (2*t) ⊆ large p t := by
    intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,le_trans (by omega) (mem_filter.mp hb).2⟩
  have he : (large p t).filter (fun b => 2*t ≤ hits p b) = large p (2*t) := by
    ext b
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨hs h,(mem_filter.mp h).2⟩⟩
  unfold pairTail mass
  rw [← he, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  split
  · exact Nat.le_add_left _ _
  · next h => rw [sq,add_zero]; exact Nat.mul_le_mul_right _ (le_of_not_ge h)

lemma pairTail_bound {t : ℕ} (hp : p.Prime) (ht : 2 ≤ t) : t * pairTail p t ≤ 200*p^2 := by
  by_cases htp : p < t
  · simp [pairTail, large_empty htp]
  have h₁ := Nat.mul_le_mul_left (2*t) (tail_split p t)
  have h₂ := pairTail_bound (t := 2*t) hp (by omega)
  nlinarith only [h₁,h₂,mass_bound hp ht]
termination_by p+1-t
decreasing_by omega

lemma energy_split (p t D : ℕ) :
    pairEnergy p ≤ t*p + D * mass p t + pairTail p D := by
  have he : pairEnergy p ≤ t*(∑ b ∈ range p, hits p b) + D * mass p t + pairTail p D := by
    unfold pairEnergy pairTail mass large
    rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases hb : D ≤ hits p b
    · rw [if_pos hb]; exact Nat.le_add_left _ _
    rw [if_neg hb, add_zero]
    by_cases hb' : t ≤ hits p b
    · rw [if_pos hb', sq]
      exact (Nat.mul_le_mul_right _ (le_of_not_ge hb)).trans (Nat.le_add_left _ _)
    rw [sq]
    exact (Nat.mul_le_mul_right _ (le_of_not_ge hb')).trans (Nat.le_add_right _ _)
  exact he.trans (by gcongr; exact sum_hits_le p _)

set_option exponentiation.threshold 4000

theorem pair_bound (hb : 24 ≤ B) (hp : p.Prime) (hl : B^1000 ≤ p) (hu : p ≤ B^1001) :
    pairEnergy p ≤ 202*p*B^499 := by
  have hB : 0 < B := by omega
  have h₁ : #(large p (B^498)) ≤ B^503 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 498) hB)
    calc
      _ = ∑ _b ∈ large p (B^498), B^498 := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ large p (B^498), hits p b := sum_le_sum fun _ he => (mem_filter.mp he).2
      _ ≤ p := sum_hits_le p _
      _ ≤ _ := hu.trans (by ring_nf; exact le_rfl)
  have h₂ : mass p (B^498) ≤ B^997 := by
    rw [mass, sum_hits]
    exact (sparse hb hp hl hu (fun _ h => (mem_Ico.mp (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2) h₁).le
  have h₃ : pairTail p (B^502) ≤ 200*p*B^499 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 502) hB)
    have hT : 2 ≤ B^502 := (show 2 ≤ B by omega).trans (Nat.le_pow (by decide))
    calc
      _ ≤ 200*p^2 := pairTail_bound hp hT
      _ = 200*p*p := by ring
      _ ≤ 200*p*B^1001 := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  calc
    _ ≤ B^498*p + B^502 * mass p (B^498) + pairTail p (B^502) := energy_split p _ _
    _ ≤ B^499*p + B^502*B^997 + 200*p*B^499 := by gcongr; decide
    _ = B^499*p + B^499*B^1000 + 200*p*B^499 := by ring
    _ ≤ B^499*p + B^499*p + 200*p*B^499 := by gcongr
    _ = _ := by ring

/-- A power saving on the second moment of factorial multiplicities. -/
theorem pair_energy_power (hp : p.Prime) (hp' : (2^1000)^1000 ≤ p) :
    pairEnergy p ^ 1000 ≤ 202^1000 * p^1499 := by
  obtain ⟨B,hb,hl,hu⟩ := choose_scale hp'
  have hB : 24 ≤ B := le_trans (show 24 ≤ 2^5 by decide)
    ((Nat.pow_le_pow_right (by decide) (show 5 ≤ 1000 by decide)).trans hb)
  calc
    _ ≤ (202*p*B^499)^1000 := Nat.pow_le_pow_left (pair_bound hB hp hl hu) _
    _ = 202^1000 * p^1000 * (B^1000)^499 := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 499]
    _ ≤ 202^1000 * p^1000 * p^499 := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add]

end Erdos478
