import Mathlib

/-!
The local matching principle used in the folded-difference argument. This is
abstract over an arbitrary additive commutative group; no Erdős conjecture is
used. The statement allows repeated summands.
-/

open Finset

namespace IndependentUpperMatching

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def IsB3 (A : Finset G) : Prop :=
  ∀ m₁ m₂ : Multiset G,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

theorem triple_unique {A : Finset G} (hA : IsB3 A)
    {a b c d e f : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hsum : a + b + c = d + e + f) :
    ({a, b, c} : Multiset G) = {d, e, f} := by
  apply hA
  · simp
  · simp
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simpa [add_assoc] using hsum

/-- If two representations of a nondifference share one positive summand,
then they are the same representation. The nondifference assumption is used
only in the disjointness hypotheses on the first representation. -/
theorem common_positive_unique {A : Finset G} (hA : IsB3 A)
    {a b bp c d cp dp : G}
    (ha : a ∈ A) (hb : b ∈ A) (hbp : bp ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcp : cp ∈ A) (hdp : dp ∈ A)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (heq : a + b - c - d = a + bp - cp - dp) :
    b = bp ∧ ({cp, dp} : Multiset G) = {c, d} := by
  have hs : b + cp + dp = bp + c + d := by
    calc
      b + cp + dp = (a + b - c - d) + (c + d + cp + dp - a) := by abel
      _ = (a + bp - cp - dp) + (c + d + cp + dp - a) := by rw [heq]
      _ = bp + c + d := by abel
  have ht := triple_unique hA hb hcp hdp hbp hc hd hs
  have hin : b ∈ ({bp, c, d} : Multiset G) := by
    rw [← ht]
    simp
  have hbmem : b = bp ∨ b = c ∨ b = d := by
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using hin
  have hbbp : b = bp := by
    rcases hbmem with h | h | h
    · exact h
    · exact (hbc h).elim
    · exact (hbd h).elim
  subst bp
  constructor
  · rfl
  · exact (Multiset.cons_inj_right b).mp ht


/-- All ordered 4-tuples with the prescribed alternating sum. -/
def FourReps (A : Finset G) (y : G) : Finset ((G × G) × (G × G)) :=
  ((A.product A).product (A.product A)).filter
    (fun p => p.1.1 + p.1.2 - p.2.1 - p.2.2 = y)

@[simp] theorem mem_fourReps {A : Finset G} {y a b c d : G} :
    ((a,b),(c,d)) ∈ FourReps A y ↔
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ a+b-c-d = y := by
  simp [FourReps, and_assoc]

private theorem pair_swap {c d cp dp : G}
    (h : ({c,d} : Multiset G) = {cp,dp}) :
    (c = cp ∧ d = dp) ∨ (c = dp ∧ d = cp) := by
  have h' : (([c,d] : List G) : Multiset G) = (([cp,dp] : List G) : Multiset G) := by
    exact h
  have hp : ([c,d] : List G).Perm [cp,dp] := Multiset.coe_eq_coe.mp h'
  have hdis := List.perm_pair.mp hp
  simpa only [List.cons.injEq, and_true] using hdis

/-- A prescribed alternating 4-sum outside A-A has at most two ordered
representations for each prescribed first positive element. -/
theorem fiber_card_le_two {A : Finset G} {y a : G} (hA : IsB3 A)
    (hy : ∀ u ∈ A, ∀ v ∈ A, y ≠ u-v) :
    ({p ∈ FourReps A y | p.1.1 = a}).card ≤ 2 := by
  classical
  let F := {p ∈ FourReps A y | p.1.1 = a}
  by_cases hF : F.Nonempty
  · obtain ⟨w, hw⟩ := hF
    rcases w with ⟨⟨a₀,b⟩,⟨c,d⟩⟩
    have hwm := Finset.mem_filter.mp hw
    have hwR := mem_fourReps.mp hwm.1
    rcases hwR with ⟨ha₀,hb,hc,hd,heq⟩
    have ha0 : a₀ = a := hwm.2
    subst a₀
    have hbc : b ≠ c := by
      intro h
      apply hy a ha₀ d hd
      calc
        y = a+b-c-d := heq.symm
        _ = a-d := by rw [h]; abel
    have hbd : b ≠ d := by
      intro h
      apply hy a ha₀ c hc
      calc
        y = a+b-c-d := heq.symm
        _ = a-c := by rw [h]; abel
    have hs : F ⊆ {((a,b),(c,d)), ((a,b),(d,c))} := by
      intro w' hw'
      rcases w' with ⟨⟨a',bp⟩,⟨cp,dp⟩⟩
      have hw'm := Finset.mem_filter.mp hw'
      have hw'R := mem_fourReps.mp hw'm.1
      rcases hw'R with ⟨ha',hbp,hcp,hdp,heq'⟩
      have ha' : a' = a := hw'm.2
      subst a'
      have h := common_positive_unique hA ha₀ hb hbp hc hd hcp hdp hbc hbd
        (heq.trans heq'.symm)
      rcases h with ⟨hb',hpair⟩
      subst bp
      have hh : ({c,d} : Multiset G) = {cp,dp} := hpair.symm
      rcases pair_swap hh with h | h
      · rcases h with ⟨rfl,rfl⟩
        simp
      · rcases h with ⟨rfl,rfl⟩
        simp
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [F, this]

/-- The universal pointwise 2|A| bound for nontrivial four-differences. -/
theorem fourReps_card_le_twice {A : Finset G} {y : G} (hA : IsB3 A)
    (hy : ∀ u ∈ A, ∀ v ∈ A, y ≠ u-v) :
    (FourReps A y).card ≤ 2 * A.card := by
  classical
  have hmap : Set.MapsTo (fun p : (G × G) × (G × G) => p.1.1)
      (FourReps A y : Set ((G × G) × (G × G))) (A : Set G) := by
    intro p hp
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact (mem_fourReps.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum fun a _ => fiber_card_le_two hA hy
    _ = 2 * A.card := by simp [Nat.mul_comm]

#print axioms fourReps_card_le_twice
#print axioms triple_unique
#print axioms common_positive_unique
end IndependentUpperMatching
