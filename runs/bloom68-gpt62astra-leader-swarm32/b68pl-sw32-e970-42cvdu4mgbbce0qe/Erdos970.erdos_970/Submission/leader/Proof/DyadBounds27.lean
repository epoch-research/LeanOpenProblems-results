import Submission.Proof.DyadTypes27

/-!
# Witnesses and bounds for active dyadic rectangles

An address is active only if it is hit by a point of the two original pair banks.
`large_witness` and `low_witness` recover that point together with both arm memberships,
the exact dyadic intervals, and the frozen-coordinate identities. The strict upper
endpoints apply to the *same* point that passes both product slabs. The parent
bounds for the lower corner follow from this occupancy, not from a cutoff imposed
on an ambient grid.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Dyad27
open Finset HostFreeze29 Volume27

section Dyads

/-- On positive naturals the logarithmic address cuts out the half-open integer dyad.
The positivity condition matters: `Nat.log 2 0 = 0`. -/
theorem log_two_eq_iff {n u : ℕ} (hn : 0 < n) :
    Nat.log 2 n = u ↔ 2 ^ u ≤ n ∧ n < 2 * 2 ^ u := by
  simpa only [pow_succ'] using
    (Nat.log_eq_iff (b := 2) (m := u) (n := n) (.inr ⟨by decide, hn.ne'⟩))

theorem bins_iff {S : Finset ℕ} {n u : ℕ} (hn : 0 < n) :
    n ∈ bins S u ↔ n ∈ S ∧ 2 ^ u ≤ n ∧ n < 2 * 2 ^ u := by
  rw [bins, mem_filter, log_two_eq_iff hn]

theorem bins_iff_of_pos {S : Finset ℕ} {n u : ℕ} (hS : ∀ a ∈ S, 0 < a) :
    n ∈ bins S u ↔ n ∈ S ∧ 2 ^ u ≤ n ∧ n < 2 * 2 ^ u := by
  by_cases h : n ∈ S
  · exact bins_iff (hS n h)
  · simp [bins, h]

/-- The cofactor cut used in the low mode keeps the original unary bank and the slab. -/
theorem clipped_iff {S : Finset ℕ} {A : Arm} {j K X E p n u : ℕ} (hn : 0 < n) :
    n ∈ clipped S u A j K X E p ↔ n ∈ S ∧ 2 ^ u ≤ n ∧ n < 2 * 2 ^ u ∧
      Slab A j K X E (p * n) := by
  simp only [clipped, mem_filter, bins_iff hn, and_assoc]

/-- Side-length estimates that use the shorter and longer sides do not require a
choice of ordering. Apply this directly to the two bounds returned by either witness. -/
theorem dyad_min_max {M N m n : ℕ} (hm : M ≤ m ∧ m < 2 * M) (hn : N ≤ n ∧ n < 2 * N) :
    (min M N ≤ min m n ∧ min m n < 2 * min M N) ∧
    (max M N ≤ max m n ∧ max m n < 2 * max M N) := by
  exact ⟨⟨min_le_min hm.1 hn.1, (min_lt_min hm.2 hn.2).trans_eq (Nat.mul_min_mul_left ..)⟩,
    ⟨max_le_max hm.1 hn.1, (max_lt_max hm.2 hn.2).trans_eq (Nat.mul_max_mul_left ..)⟩⟩

end Dyads

section Banks
variable {C : Palette} {A B : Arm} {R : ℕ} {z : Shell} {x : Quad}

/-- The two arms are independent. On each arm the tag and rest use unary banks;
only the slab tests their product. -/
theorem mem_quads_iff_banks : x ∈ quads C A B R z ↔
    (x.1.1 ∈ tagBank C A z.j z.K ∧ x.1.2 ∈ restBank C A z.j z.K (z.X R) ∧
      Slab A z.j z.K (z.X R) z.E (x.1.1 * x.1.2)) ∧
    (x.2.1 ∈ tagBank C B z.k z.K ∧ x.2.2 ∈ restBank C B z.k z.K (z.X R) ∧
      Slab B z.k z.K (z.X R) z.E' (x.2.1 * x.2.2)) := by
  simp only [quads, pairBank, mem_product, mem_filter, and_assoc]

/-- Unary support facts can also be used on a bank before testing a product slab. -/
theorem tagBank_on {j K p : ℕ} (hp : p ∈ tagBank C A j K) :
    On (tagSet C A) p ∧ On C.F p := by
  classical
  have h : Shape C A 1 p 1 := ⟨On.one _, (mem_filter.mp hp).1, On.one _⟩
  exact ⟨h.tagOn, h.tagMatched⟩

theorem restBank_on {j K X n : ℕ} (hn : n ∈ restBank C A j K X) :
    On (C.F \ tagSet C A) n ∧ On C.F n := by
  classical
  have h : On (C.F \ tagSet C A) n := (mem_filter.mp hn).2.1
  exact ⟨h, h.mono (fun _ hq ↦ hq.1)⟩

theorem offBank_on {j K X E : ℕ} (hE : E ∈ offBank C A j K X) : On C.Fᶜ E := by
  classical
  exact (mem_filter.mp hE).2.2.1

/-- Full `Shape` for the actual off-host factor; no cleanliness or truncation
hypotheses are needed. -/
theorem shape_of_mem_banks {j K X E p n : ℕ} (hE : E ∈ offBank C A j K X)
    (hp : p ∈ tagBank C A j K) (hn : n ∈ restBank C A j K X) : Shape C A E p n := by
  classical
  exact ⟨offBank_on hE, (mem_filter.mp hp).1, (restBank_on hn).1⟩

theorem shapes_of_mem_quads (hx : x ∈ quads C A B R z)
    (hE : z.E ∈ offBank C A z.j z.K (z.X R)) (hE' : z.E' ∈ offBank C B z.k z.K (z.X R)) :
    Shape C A z.E x.1.1 x.1.2 ∧ Shape C B z.E' x.2.1 x.2.2 := by
  obtain ⟨⟨hp, hn, _⟩, hp', ht, _⟩ := mem_quads_iff_banks.mp hx
  exact ⟨shape_of_mem_banks hE hp hn, shape_of_mem_banks hE' hp' ht⟩

/-- Matching support of the four original variables does not need either off-bank. -/
theorem matched_of_mem_quads (hx : x ∈ quads C A B R z) :
    On C.F x.1.1 ∧ On C.F x.1.2 ∧ On C.F x.2.1 ∧ On C.F x.2.2 := by
  obtain ⟨⟨hp, hn, _⟩, hp', ht, _⟩ := mem_quads_iff_banks.mp hx
  exact ⟨(tagBank_on hp).2, (restBank_on hn).2, (tagBank_on hp').2, (restBank_on ht).2⟩

theorem pos_of_mem_quads (hx : x ∈ quads C A B R z) :
    0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ 0 < x.2.2 := by
  obtain ⟨hp, hn, hp', ht⟩ := matched_of_mem_quads hx
  exact ⟨hp.1, hn.1, hp'.1, ht.1⟩

end Banks

section Slabs
variable {A : Arm} {j K X E v R : ℕ}

/-- The strict lower cutoff on `d = j*K*(E*v)` rules out *every* zero factor. -/
theorem factors_pos_of_slab (h : Slab A j K X E v) :
    0 < j ∧ 0 < K ∧ 0 < E ∧ 0 < v := by
  have hd : 0 < j * (K * (E * v)) := (Nat.zero_le _).trans_lt h.2.2.2.1
  have hm := Nat.pos_of_mul_pos_left hd
  have hx := Nat.pos_of_mul_pos_left hm
  exact ⟨Nat.pos_of_mul_pos_right hd, Nat.pos_of_mul_pos_right hm,
    Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_left hx⟩

/-- Exact numeric endpoints on the witnessed product `v`. In particular this
also works for the baseline arm with dummy tag `1`. -/
theorem product_bounds_of_slab (h : Slab A j K X E v) :
    max (A.mLo / (K * E)) (A.dLo / (j * K * E)) < v ∧
      v ≤ min (X / E) (min (A.mHi / (K * E)) (A.dHi / (j * K * E))) := by
  obtain ⟨hj, hK, hE, _⟩ := factors_pos_of_slab h
  exact (slab_iff A X v hj hK hE).mp h

/-- The actual monomial obeys both parent caps, and the opened monomial
obeys both ends of the `d` cutoff. No estimate replacing `R/K` by a real quotient. -/
theorem size_bounds_of_slab (h : Slab A j K (R / K) E v) :
    (A.mLo < K * (E * v) ∧ K * (E * v) ≤ min R A.mHi) ∧
      A.dLo < j * (K * (E * v)) ∧ j * (K * (E * v)) ≤ A.dHi := by
  have hR := (Nat.mul_le_mul_left K h.1).trans (Nat.mul_div_le R K)
  exact ⟨⟨h.2.1, le_min hR h.2.2.1⟩, h.2.2.2⟩

end Slabs

section Active
variable {C : Palette} {A B : Arm} {R : ℕ} {z : Shell} {b : Rect} {mode : Bool}

/-- Recover an original point, rather than just four separately nonempty projections. -/
theorem active_witness (hb : b ∈ active C A B R z mode) :
    ∃ x ∈ quads C A B R z, addr z mode x = b := mem_image.mp hb

theorem shell_of_mem_active (hb : b ∈ active C A B R z mode) : shell b = z := by
  obtain ⟨x, _, rfl⟩ := active_witness hb
  exact shell_addr z mode x

theorem shell_coords_of_mem_active (hb : b ∈ active C A B R z mode) :
    b.a 0 = z.g ∧ b.a 1 = z.r ∧ b.a 2 = z.E ∧ b.a 3 = z.E' ∧
      b.j 0 = z.j ∧ b.j 1 = z.k := by
  obtain rfl := shell_of_mem_active hb
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Large mode: `p,n` vary in the two indicated dyads, while **both** members
of the second arm are frozen. All facts are about one and the same quadruple. -/
theorem large_witness (hb : b ∈ active C A B R z true) :
    ∃ p n p' t : ℕ, ((p, n), (p', t)) ∈ quads C A B R z ∧ addr z true ((p, n), (p', t)) = b ∧
      (p ∈ tagBank C A z.j z.K ∧ n ∈ restBank C A z.j z.K (z.X R) ∧
        Slab A z.j z.K (z.X R) z.E (p * n)) ∧
      (p' ∈ tagBank C B z.k z.K ∧ t ∈ restBank C B z.k z.K (z.X R) ∧
        Slab B z.k z.K (z.X R) z.E' (p' * t)) ∧
      (0 < p ∧ 0 < n ∧ 0 < p' ∧ 0 < t) ∧
      (2 ^ b.h 0 ≤ p ∧ p < 2 * 2 ^ b.h 0) ∧ (2 ^ b.h 1 ≤ n ∧ n < 2 * 2 ^ b.h 1) ∧
      b.a 4 = 1 ∧ b.a 5 = p' ∧ b.a 6 = t := by
  obtain ⟨⟨⟨p, n⟩, p', t⟩, hx, rfl⟩ := active_witness hb
  obtain ⟨hA, hB⟩ := mem_quads_iff_banks.mp hx
  have hpos := pos_of_mem_quads hx
  exact ⟨p, n, p', t, hx, rfl, hA, hB, hpos,
    (log_two_eq_iff hpos.1).mp rfl, (log_two_eq_iff hpos.2.1).mp rfl, rfl, rfl, rfl⟩

/-- Low mode: `n,t` vary in dyads on *different* arms; both actual tags are frozen.
The products in the slab tests use precisely those tags, not surrogate lower corners. -/
theorem low_witness (hb : b ∈ active C A B R z false) :
    ∃ p n p' t : ℕ, ((p, n), (p', t)) ∈ quads C A B R z ∧ addr z false ((p, n), (p', t)) = b ∧
      (p ∈ tagBank C A z.j z.K ∧ n ∈ restBank C A z.j z.K (z.X R) ∧
        Slab A z.j z.K (z.X R) z.E (p * n)) ∧
      (p' ∈ tagBank C B z.k z.K ∧ t ∈ restBank C B z.k z.K (z.X R) ∧
        Slab B z.k z.K (z.X R) z.E' (p' * t)) ∧
      (0 < p ∧ 0 < n ∧ 0 < p' ∧ 0 < t) ∧
      (2 ^ b.h 0 ≤ n ∧ n < 2 * 2 ^ b.h 0) ∧ (2 ^ b.h 1 ≤ t ∧ t < 2 * 2 ^ b.h 1) ∧
      b.a 4 = p ∧ b.a 5 = p' ∧ b.a 6 = 1 := by
  obtain ⟨⟨⟨p, n⟩, p', t⟩, hx, rfl⟩ := active_witness hb
  obtain ⟨hA, hB⟩ := mem_quads_iff_banks.mp hx
  have hpos := pos_of_mem_quads hx
  exact ⟨p, n, p', t, hx, rfl, hA, hB, hpos,
    (log_two_eq_iff hpos.2.1).mp rfl, (log_two_eq_iff hpos.2.2.2).mp rfl, rfl, rfl, rfl⟩

theorem j_le_of_mem_active {J : ℕ} (hb : b ∈ active C A B R z mode)
    (hj : z.j ≤ J) (hk : z.k ≤ J) : ∀ i, b.j i ≤ J := by
  obtain rfl := shell_of_mem_active hb
  intro i
  fin_cases i
  · exact hj
  · exact hk

/-- Unlike off-bank membership, positivity of the shell follows from activity alone. -/
theorem shell_pos_of_mem_active (hb : b ∈ active C A B R z mode) :
    0 < z.g ∧ 0 < z.r ∧ 0 < z.E ∧ 0 < z.E' ∧ 0 < z.j ∧ 0 < z.k := by
  obtain ⟨x, hx, _⟩ := active_witness hb
  obtain ⟨⟨_, _, hA⟩, _, _, hB⟩ := mem_quads_iff_banks.mp hx
  obtain ⟨hj, hK, hE, _⟩ := factors_pos_of_slab hA
  obtain ⟨hk, _, hE', _⟩ := factors_pos_of_slab hB
  exact ⟨Nat.pos_of_mul_pos_right hK, Nat.pos_of_mul_pos_left hK, hE, hE', hj, hk⟩

/-- All seven harmonic-weight coordinates, including true frozen coordinates
and dummy factors, are positive. -/
theorem a_pos_of_mem_active (hb : b ∈ active C A B R z mode) : ∀ i, 0 < b.a i := by
  obtain ⟨hg, hr, hE, hE', _, _⟩ := shell_pos_of_mem_active hb
  obtain ⟨x, hx, rfl⟩ := active_witness hb
  obtain ⟨hp, _, hp', ht⟩ := pos_of_mem_quads hx
  cases mode <;> intro i <;> fin_cases i <;> first | assumption | exact Nat.zero_lt_one

/-- Both lower corners fit inside the monomial cutoffs of their *own* arms. -/
theorem parent_size_bounds_of_mem_active (hb : b ∈ active C A B R z mode) :
    b.left mode ≤ min R A.mHi ∧ b.right mode ≤ min R B.mHi := by
  obtain ⟨x, hx, rfl⟩ := active_witness hb
  obtain ⟨⟨_, _, hA⟩, _, _, hB⟩ := mem_quads_iff_banks.mp hx
  have hleft := (size_bounds_of_slab (R := R) hA).1.2
  have hright := (size_bounds_of_slab (R := R) hB).1.2
  obtain ⟨hp, hn, _, ht⟩ := pos_of_mem_quads hx
  have lower {K E v w U : ℕ} (h : v ≤ w) (hm : K * (E * w) ≤ U) : K * (E * v) ≤ U :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans hm
  have hp₀ := Nat.pow_log_le_self 2 hp.ne'
  have hn₀ := Nat.pow_log_le_self 2 hn.ne'
  have ht₀ := Nat.pow_log_le_self 2 ht.ne'
  cases mode with
  | false =>
    simpa [addr, Rect.left, Rect.right, Rect.M, Rect.N, Rect.pack, Shell.K, mul_assoc] using
      And.intro (lower (Nat.mul_le_mul_left _ hn₀) hleft) (lower (Nat.mul_le_mul_left _ ht₀) hright)
  | true =>
    simpa [addr, Rect.left, Rect.right, Rect.M, Rect.N, Rect.pack, Shell.K, mul_assoc] using
      And.intro (lower (Nat.mul_le_mul hp₀ hn₀) hleft) hright

theorem parent_bounds_of_mem_active (hb : b ∈ active C A B R z mode) :
    b.left mode ≤ R ∧ b.right mode ≤ R := by
  obtain ⟨hA, hB⟩ := parent_size_bounds_of_mem_active hb
  exact ⟨hA.trans (min_le_left ..), hB.trans (min_le_left ..)⟩

end Active
end Erdos970.Dyad27
