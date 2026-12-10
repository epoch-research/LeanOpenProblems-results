import Submission.ResampleCycles

/-! Finite resampling in a fixed endpoint fiber, and summation of the resulting bounds
using the arm-pair/cycle equivalence. -/

namespace Erdos571.Resampling

open scoped Classical in
/-- The two-coordinate resampling bound. If every family has a failed ordered pair of
*different indices*, failures occupy at least `1 / (card I)^2` of the ordered pairs.
The proof works also for empty walk fibers. -/
theorem pair_cover_bound {I W : Type} [Fintype I] [Fintype W] (R : W × W → Prop)
    (cover : ∀ f : I → W, ∃ i j, i ≠ j ∧ R (f i, f j)) :
    Fintype.card (W × W) ≤ Fintype.card I ^ 2 * Fintype.card {p // R p} := by
  cases isEmpty_or_nonempty W with
  | inl h => simp
  | inr h =>
    choose i j hne hR using cover
    let write (f : I → W) (a b : I) (v : W × W) := Function.update (Function.update f a v.1) b v.2
    let S := (I × I) × {p // R p} × (I → W)
    let encode (s : (I → W) × (W × W)) : S :=
      ((i s.1, j s.1), ⟨(s.1 (i s.1), s.1 (j s.1)), hR s.1⟩, write s.1 (i s.1) (j s.1) s.2)
    let decode (s : S) : (I → W) × (W × W) :=
      (write s.2.2 s.1.1 s.1.2 s.2.1.val, s.2.2 s.1.1, s.2.2 s.1.2)
    have he : Function.LeftInverse decode encode := by
      rintro ⟨f,x,y⟩
      apply Prod.ext
      · funext n
        by_cases hb : n = j f
        · subst n; simp [encode,decode,write]
        by_cases ha : n = i f
        · subst n; simp [encode,decode,write,Function.update_of_ne,hb]
        · simp [encode,decode,write,Function.update_of_ne,ha,hb]
      · simp [encode,decode,write, Function.update_of_ne (hne f)]
    have hc := Fintype.card_le_of_injective _ he.injective
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card (I → W)) _ Fintype.card_pos
    simpa only [S, Fintype.card_prod, pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc

variable {X : Type} {G : SimpleGraph X} {k : ℕ}

/-- An endpoint pair supports an `I`-indexed family for which *all* ordered pairs
of distinct indices give cycles satisfying `Q`. -/
def Supports (I : Type) (Q : CycSeq G k → Prop) (ab : X × X) : Prop :=
  ∃ p : I → Arm G k ab, ∀ i j, i ≠ j → Q (join (p i, p j))

open scoped Classical in
/-- The exceptional endpoint pairs, counted with their squared walk multiplicities. -/
theorem unsupported_bound [Fintype X] (I : Type) [Fintype I] (Q : CycSeq G k → Prop) :
    Fintype.card {z : CycSeq G k // ¬Supports I Q (ends z)} ≤
      Fintype.card I ^ 2 * Fintype.card {z : CycSeq G k // ¬Q z} := by
  have A := sum_pair_event G k (fun z => ¬Supports I Q (ends z))
  have B := sum_pair_event G k (fun z => ¬Q z)
  -- Forget the particular decision procedure used in each subtype's `Fintype`.
  simp only [← Nat.card_eq_fintype_card] at A B ⊢
  rw [← A, ← B, Finset.mul_sum]
  apply Finset.sum_le_sum; intro ab _
  by_cases hs : Supports I Q ab
  · have : IsEmpty {p : ArmPair G k ab // ¬Supports I Q (ends (join p))} :=
      ⟨fun p => p.property (by rwa [ends_join])⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]; exact Nat.zero_le _
  · have hsub := Fintype.card_subtype_le (fun p : ArmPair G k ab => ¬Supports I Q (ends (join p)))
    have hcov := pair_cover_bound (I := I) (fun p : ArmPair G k ab => ¬Q (join p)) (by
      intro f
      by_contra! hn
      exact hs ⟨f, fun i j hij => by simpa using hn i j hij⟩)
    simpa only [← Nat.card_eq_fintype_card] using hsub.trans hcov

open scoped Classical in
/-- The second resampling: if failures are sparse there is one endpoint fiber with a
simultaneously successful family. -/
theorem exists_support [Fintype X] (I : Type) [Fintype I] (Q : CycSeq G k → Prop)
    (h : Fintype.card I ^ 2 * Fintype.card {z // ¬ Q z} < Fintype.card (CycSeq G k)) :
    ∃ ab : X × X, Supports I Q ab := by
  by_contra! hn
  have hc := Fintype.card_congr (Equiv.subtypeUnivEquiv (fun z : CycSeq G k => hn (ends z)))
  have hb := unsupported_bound I Q
  rw [hc] at hb
  exact (not_lt_of_ge hb) h

/-- Richness at the opposite vertices after one rotation, as well as simplicity. -/
def GoodPair (T : ℕ) (z : CycSeq G k) : Prop :=
  Function.Injective z.val ∧ Supports (Fin T) (fun w : CycSeq G k => Function.Injective w.val)
    (ends (rotate 1 z))

open scoped Classical in
/-- Rotation preserves the weighted endpoint count. Thus a failed test costs at most
`1 + T^2` times the number of non-simple labelled cycles. -/
theorem failed_bound [Fintype X] (G : SimpleGraph X) (k T : ℕ) :
    Fintype.card {z : CycSeq G k // ¬GoodPair T z} ≤ (1 + T^2) * badCycles G k := by
  let simple (z : CycSeq G k) := Function.Injective z.val
  let poor (z : CycSeq G k) := ¬ Supports (Fin T) simple (ends z)
  have hr : Fintype.card {z : CycSeq G k // poor (rotate 1 z)} = Fintype.card {z // poor z} :=
    Fintype.card_congr ((rotate 1).subtypeEquivOfSubtype (p := poor))
  have hp : Fintype.card {z // poor z} ≤ T^2 * badCycles G k := by
    simpa only [simple, poor, badCycles, ← Nat.card_eq_fintype_card, Nat.card_fin] using
      unsupported_bound (Fin T) simple
  calc
    _ ≤ Fintype.card {z : CycSeq G k // ¬simple z ∨ poor (rotate 1 z)} := by
      apply Fintype.card_subtype_mono; intro z hz
      exact not_and_or.mp hz
    _ ≤ Fintype.card {z : CycSeq G k // ¬simple z} + Fintype.card {z : CycSeq G k // poor (rotate 1 z)} :=
      Fintype.card_subtype_or _ _
    _ ≤ badCycles G k + T^2 * badCycles G k := Nat.add_le_add_left (hr.le.trans hp) _
    _ = _ := by rw [add_mul, one_mul]

end Erdos571.Resampling
