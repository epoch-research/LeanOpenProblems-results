import Submission.FanDefs

/-! # Monochromatic bundles in a projection of the fan gadget -/

namespace Erdos713.Fan

private abbrev Bad {r : ℕ} {P : Type*} (L : Clone r → P) (B : Bundle) :=
  {q : Port r // q.src.owner = B ∧ L q.src ≠ L q.dst}

private theorem same_owner {r : ℕ} (q : Port r) : q.dst.owner = q.src.owner := by
  cases q <;> rfl

open scoped Classical in
/-- For a bad port, all its local witnesses project to the same label as the
bundle center. Different port/index pairs use different witnesses. -/
private theorem card_bad_lt {r : ℕ} (hr : 0 < r) {P : Type*} [Fintype P]
    (I : P → P → Prop)
    (huniq : ∀ {a b l l' : P}, a ≠ b → I a l → I b l → I a l' → I b l' → l = l')
    (L : Clone r → P) (R : Right r → P) (hi : ∀ x y, rel x y → I (L x) (R y))
    (hcap : ∀ v, Fintype.card {y : Right r // R y = v} ≤ s r) (B : Bundle) :
    Fintype.card (Bad L B) < r := by
  let witness : Bad L B × Fin (m r) → {y : Right r // R y = R (.center B)} :=
    fun ⟨q, j⟩ ↦ ⟨.loc q.val j, huniq q.property.2
      (hi _ _ (Or.inl rfl)) (hi _ _ (Or.inr rfl))
      (hi _ _ q.property.1) (hi _ _ ((same_owner q.val).trans q.property.1))⟩
  have hinj : Function.Injective witness := by
    rintro ⟨q, j⟩ ⟨q', j'⟩ heq
    have he : Right.loc q.val j = Right.loc q'.val j' := congrArg Subtype.val heq
    obtain ⟨hq, hj⟩ := Right.loc.inj he
    exact Prod.ext (Subtype.ext hq) hj
  have hle : Fintype.card (Bad L B) * m r ≤ s r := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_le_of_injective witness hinj).trans (hcap (R (.center B)))
  have hlt : s r < r * m r := Nat.lt_mul_div_succ (s r) hr
  exact lt_of_not_ge fun h ↦ hlt.not_ge ((Nat.mul_le_mul_right _ h).trans hle)

/-- Record either the first or the last index of a port (the same index for a
start or end port). -/
private def portIndex {r : ℕ} (first : Bool) : Port r → Fin r
  | .omid _ i j | .emid _ _ i j => if first then i else j
  | .ostart _ i | .oend _ i | .estart _ i | .eend _ i => i

open scoped Classical in
/-- In either position an index can be chosen which occurs in no bad port. -/
private theorem clean_index {r : ℕ} {P : Type*} {L : Clone r → P} {B : Bundle}
    (hc : Fintype.card (Bad L B) < r) (first : Bool) :
    ∃ k : Fin r, ∀ q : Port r, q.src.owner = B → portIndex first q = k →
      L q.src = L q.dst := by
  let f : Bad L B → Fin r := fun q ↦ portIndex first q.val
  have hn : ¬ Function.Surjective f := by
    intro hs
    exact hc.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hs)
  obtain ⟨k, hk⟩ := not_forall.mp hn
  refine ⟨k, fun q hB hi ↦ ?_⟩
  by_contra hq
  exact hk ⟨⟨q, hB, hq⟩, hi⟩

open scoped Classical in
/-- Move forward using a clean first index, then back from layer 1 using a
clean last index to reach arbitrary vertices of layer 0. -/
private theorem odd_mono {r : ℕ} {P : Type*} (L : Clone r → P) (o : OddSlot)
    (hc : Fintype.card (Bad L o.owner) < r) :
    L (.odd o) = L (.anchor o.owner) ∧
    ∀ l i, L (.olayer o l i) = L (.anchor o.owner) := by
  obtain ⟨a, ha⟩ := clean_index hc true
  obtain ⟨b, hb⟩ := clean_index hc false
  have h₀ : L (.olayer o 0 a) = L (.anchor o.owner) := (ha (.ostart o a) rfl rfl).symm
  have h₁ (i : Fin r) : L (.olayer o 1 i) = L (.anchor o.owner) :=
    (ha (.omid o a i) rfl rfl).symm.trans h₀
  refine ⟨(ha (.oend o a) rfl rfl).symm.trans (h₁ a), ?_⟩
  intro l i
  fin_cases l
  · exact (hb (.omid o i b) rfl rfl).trans (h₁ b)
  · exact h₁ i

open scoped Classical in
private theorem even_mono {r : ℕ} {P : Type*} (L : Clone r → P) (e : EvenSlot r)
    (hc : Fintype.card (Bad L (.inr (colOf e.1))) < r) :
    L (.even e) = L (.anchor (.inr (colOf e.1))) ∧
    ∀ l i, L (.elayer e l i) = L (.anchor (.inr (colOf e.1))) := by
  obtain ⟨a, ha⟩ := clean_index hc true
  obtain ⟨b, hb⟩ := clean_index hc false
  have h₀ : L (.elayer e 0 a) = L (.anchor (.inr (colOf e.1))) := (ha (.estart e a) rfl rfl).symm
  have h₁ (i : Fin r) : L (.elayer e 1 i) = L (.anchor (.inr (colOf e.1))) :=
    (ha (.emid e 0 a i) rfl rfl).symm.trans h₀
  have h₂ (i : Fin r) : L (.elayer e 2 i) = L (.anchor (.inr (colOf e.1))) :=
    (ha (.emid e 1 a i) rfl rfl).symm.trans (h₁ a)
  refine ⟨(ha (.eend e a) rfl rfl).symm.trans (h₂ a), ?_⟩
  intro l i
  fin_cases l
  · exact (hb (.emid e 0 i b) rfl rfl).trans (h₁ b)
  · exact h₁ i
  · exact h₂ i

open scoped Classical in
/-- A projection to an incidence relation with unique joins and right fibers
of size at most `s r` maps every clone to the image of its bundle's anchor. -/
theorem bundle_mono {r : ℕ} (hr : 0 < r) {P : Type*} [Fintype P] (I : P → P → Prop)
    (huniq : ∀ {a b l l' : P}, a ≠ b → I a l → I b l → I a l' → I b l' → l = l')
    (L : Clone r → P) (R : Right r → P) (hi : ∀ x y, rel x y → I (L x) (R y))
    (hcap : ∀ v, Fintype.card {y : Right r // R y = v} ≤ s r) :
    ∀ x, L x = L (.anchor x.owner) := by
  have hbad := card_bad_lt hr I huniq L R hi hcap
  intro x
  cases x with
  | anchor B => rfl
  | odd o => exact (odd_mono L o (hbad _)).1
  | even e => exact (even_mono L e (hbad _)).1
  | olayer o l i => exact (odd_mono L o (hbad _)).2 l i
  | elayer e l i => exact (even_mono L e (hbad _)).2 l i

end Erdos713.Fan

