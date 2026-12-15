import FormalConjecturesUtil

/-!
# Finite ingredients for marked p-adic digit blocks

A marker reveals whether zero, one, or two summands are active, even for
diagonal sums. The overlap bound is the local finite pigeonhole step used in
the paper proof of the affine-averaged collision lower bound. This file does
not formalize the full multiblock probability argument.
-/

namespace AgentP

/-- A padded digit: `B + d` for an active summand, `0` for an inactive one. -/
def markedDigit (B d : ℕ) (active : Bool) : ℕ :=
  if active then B + d else 0

def activeCount (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 1 else 0)

/-- Equality of two marked digit-sums determines the number of active
summands. The hypotheses explicitly allow repeated digits and summands. -/
theorem marked_sum_recovers_count (B x y z w : ℕ) (a b c d : Bool)
    (hx : x < B) (hy : y < B) (hz : z < B) (hw : w < B)
    (h : markedDigit B x a + markedDigit B y b =
      markedDigit B z c + markedDigit B w d) :
    activeCount a b = activeCount c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [markedDigit, activeCount] <;> omega

/-- A two-sum of marked digits fits in radix `4B`, so independent
coordinates have no carries. -/
theorem marked_sum_lt_radix (B x y : ℕ) (a b : Bool)
    (hB : 0 < B) (hx : x < B) (hy : y < B) :
    markedDigit B x a + markedDigit B y b < 4 * B := by
  cases a <;> cases b <;> simp_all [markedDigit] <;> omega

/-- The ordinary cyclic residues `0,1,...,B-d-1`. -/
def digitPrefix (B d : ℕ) : Finset (ZMod B) :=
  (Finset.range (B-d)).image (fun x : ℕ => (x : ZMod B))

/-- Their representatives do not wrap, so the prefix has exactly `B-d`
residues. -/
theorem digitPrefix_card (B d : ℕ) : (digitPrefix B d).card = B-d := by
  rw [digitPrefix, Finset.card_image_iff.mpr, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < B := lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.sub_le _ _)
  have hb' : b < B := lt_of_lt_of_le (Finset.mem_range.mp hb) (Nat.sub_le _ _)
  have hm := (ZMod.natCast_eq_natCast_iff' a b B).mp hab
  simpa only [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hm

/-- Every cyclic shift of a prefix of length `B-d` intersects it in at
least `B-2d` elements. This is uniform in the shift. -/
theorem digitPrefix_shift_overlap (B d : ℕ) (hB : 0 < B) (hd : d ≤ B)
    (s : ZMod B) :
    B ≤ 2*d + ((digitPrefix B d) ∩ (digitPrefix B d).image (fun x => x+s)).card := by
  let : NeZero B := ⟨hB.ne'⟩
  let A := digitPrefix B d
  let C := A.image (fun x : ZMod B => x+s)
  have hcardA : A.card = B-d := digitPrefix_card B d
  have hcardC : C.card = A.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact add_right_cancel hxy
  have hu := Finset.card_union_add_card_inter A C
  have hbounded : (A ∪ C).card ≤ B := by
    simpa only [ZMod.card] using Finset.card_le_univ (A ∪ C)
  change B ≤ 2*d + (A ∩ C).card
  omega

/-- In a Sidon lower stage, a given ordered high pair can conflict with at
most one ordered lower pair. Thus a single-stage collision count is twice
the number of edges in the corresponding undirected conflict graph. -/
theorem ordered_lower_pair_unique {S : Set ℕ} (hSid : IsSidon S)
    (x y q s q' s' : ℕ) (hq : q ∈ S) (hs : s ∈ S)
    (hq' : q' ∈ S) (hs' : s' ∈ S) (hqs : q ≠ s)
    (h : x + q = y + s) (h' : x + q' = y + s') :
    q = q' ∧ s = s' := by
  have heq : q + s' = q' + s := by omega
  rcases hSid q hq q' hq' s' hs' s hs heq with h₁ | h₂
  · exact ⟨h₁.1, h₁.2.symm⟩
  · exact False.elim (hqs h₂.1)


#print axioms marked_sum_recovers_count
#print axioms marked_sum_lt_radix
#print axioms digitPrefix_shift_overlap
#print axioms ordered_lower_pair_unique

end AgentP
