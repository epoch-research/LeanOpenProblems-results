import Submission.E713.TransportOverlap
import Submission.E713.TransportTriples

/-! # A positive supply of successful ordered triples

We count with replacement, including equal parents in the ambient sum. The
three error terms are for equal parents, a parent meeting a pin, and two
pins meeting. Only the last error needs the little-o codegree estimate.
-/
namespace E713.Pack.Transport
open SimpleGraph Finset Gadget Fan
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

noncomputable def good (G : SimpleGraph V) (E : Bottom G) (q : V × V) :=
  (triples (children G E q)).filter fun t => q.1 ≠ q.2 ∧
    ¬anyOne (parentHit G E q) t ∧ ¬anyPair (clash G E) t

theorem good_le (win : Window G R K) (E : Bottom G) (q : V × V) :
    (good G E q).card ≤ (K*R)^4 * (children G E q).card := calc
  _ ≤ (triples (children G E q)).card := card_filter_le ..
  _ ≤ _ := by
    rw [triples_card]; nlinarith only [Nat.mul_le_mul_right (children G E q).card (Nat.pow_le_pow_left (children_cap win E q) 2)]

/-- Crude local union bound. In particular we do not presume independence
of the labels inside one certificate. -/
private theorem local_bound (win : Window G R K) (E : Bottom G) (q : V × V) :
    (children G E q).card^3 ≤ (good G E q).card + (if q.1 = q.2 then (K*R)^6 else 0) +
      (3*(K*R)^4)*(hits G E q).card + (3*(K*R)^2)*(clashes G E q).card := by
  classical
  let S := children G E q
  have cap : S.card ≤ (K*R)^2 := children_cap win E q
  by_cases he : q.1 = q.2
  · rw [if_pos he]; nlinarith only [Nat.pow_le_pow_left cap 3, Nat.zero_le (good G E q).card,
      Nat.zero_le (3*(K*R)^4*(hits G E q).card),Nat.zero_le (3*(K*R)^2*(clashes G E q).card)]
  rw [if_neg he,add_zero]
  let A := anyOne (parentHit G E q)
  let B := anyPair (clash G E)
  have h := cover_three (good G E q) ((triples S).filter A) ((triples S).filter B) (triples S) (by
    intro t ht; by_cases ha : A t
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht,ha⟩))
    by_cases hb : B t
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨ht,hb⟩))
    exact Or.inl (mem_filter.mpr ⟨ht,he,ha,hb⟩))
  rw [triples_card] at h
  have ha : ((triples S).filter A).card ≤ 3*(hits G E q).card*S.card^2 := one_bound ..
  have hb : ((triples S).filter B).card ≤ 3*(clashes G E q).card*S.card := pair_bound ..
  change S.card^3 ≤ _
  nlinarith only [h,ha,hb,Nat.mul_le_mul_left (3*(hits G E q).card) (Nat.pow_le_pow_left cap 2),
    Nat.mul_le_mul_left (3*(clashes G E q).card) cap]

/-- Global bound with the error terms at their actual scales. -/
theorem triple_errors (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) (hR : 0 < R) :
    (∑ q, (children G E q).card^3) ≤ (∑ q, (good G E q).card) +
      (K^6+126*K^5)*R^9 + (3*K^3)*R^5*moment G := by
  have diag : (∑ q : V × V, if q.1 = q.2 then (K*R)^6 else 0) ≤ K^6*R^9 := calc
    _ = Fintype.card V*(K*R)^6 := by rw [Fintype.sum_prod_type]; simp
    _ ≤ K^6*R^8 := by nlinarith only [Nat.mul_le_mul_right ((K*R)^6) win.card_le]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (by decide))
  have e := sum_le_sum (s := univ) fun q _ => local_bound win E q
  simp only [sum_add_distrib,← mul_sum] at e
  nlinarith only [e,diag,Nat.mul_le_mul_left (3*(K*R)^4) (hit_sum win E),
    Nat.mul_le_mul_left (3*(K*R)^2) (clash_sum win load)]

/-- An integer reciprocal density for the third moment of the child counts. -/
def cubeDen (K : ℕ) := (2*(K+1)^3)^3

private theorem raw_mass (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) :
    R^10 ≤ cubeDen K * ∑ q, (children G E q).card^3 := by
  let k := fun q => (children G E q).card
  let b := 2*(K+1)^3
  have pt (q : V × V) : b*R^4*k q ≤ R^6 + b^3*k q^3 := by
    by_cases h : b*k q ≤ R^2
    · nlinarith only [Nat.mul_le_mul_left (R^4) h, Nat.zero_le (b^3*k q^3)]
    · have h' := Nat.pow_le_pow_left (le_of_not_ge h) 2
      nlinarith only [Nat.mul_le_mul_right (b*k q) h',Nat.zero_le (R^6)]
  have e := sum_le_sum (s := univ) fun q _ => pt q
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at e
  have bbig : 2*K^3 ≤ b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ ..) _)
  change R^10 ≤ b^3 * ∑ q, k q^3
  have low : R^6 ≤ K^3 * ∑ q, k q := child_mass win load
  nlinarith only [e,Nat.mul_le_mul_right (R^6) (pair_cap win),Nat.mul_le_mul_right (R^4 * ∑ q, k q) bbig,
    Nat.mul_le_mul_left (2*R^4) low]

/-- Half the lower bound for raw triple mass survives all three exclusions. -/
theorem good_mass (K : ℕ) : ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Window G R K → H.Free G → ∀ E : Bottom G, E.Loaded G R K →
      R^10 ≤ (2*cubeDen K) * ∑ q, (good G E q).card := by
  let C := cubeDen K
  let A := K^6+126*K^5
  let B := 3*K^3
  obtain ⟨R₁,h₁⟩ := moment_small K (4*C*B)
  refine ⟨1+R₁+4*C*A, ?_⟩
  intro R hR V _ G win hf E load
  have pos : 0 < R := by omega
  have m := h₁ R (by omega) V G win hf
  have e : (∑ q, (children G E q).card^3) ≤ (∑ q, (good G E q).card) + A*R^9 + B*R^5*moment G :=
    triple_errors win load pos
  have lo : R^10 ≤ C * ∑ q, (children G E q).card^3 := raw_mass win load
  change R^10 ≤ 2*C*_
  have ha : 4*C*A ≤ R := by omega
  nlinarith only [Nat.mul_le_mul_left (4*C) e,Nat.mul_le_mul_right (R^9) ha,
    Nat.mul_le_mul_right (R^5) m,lo]

end E713.Pack.Transport
