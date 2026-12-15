import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# A classical Erdős–Rado upper bound for 3-uniform Ramsey numbers

This file is independent of `Submission/Spec.lean`.  It proves an upper bound,
not a resolution of either statement in the specification.  In particular the
linear top exponent is compatible with the conjectured lower bound.

We select vertices one at a time.  If `U` vertices have already been selected,
we restrict the remaining reservoir to one class for each of the `|U|` binary
triple-color labels.  The loss is at most `2 ^ |U|`.  An order-free frame records
that colors of already selected triples are induced by pair colors in the final
reservoir.  An application of the graph Ramsey bound then completes the proof.
-/

namespace Erdos564.CanonicalUpperNew

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- One of two binary-label classes has at least half the elements. -/
theorem large_label_class (A : Finset α) (label : α → Bool) :
    ∃ B : Finset α, B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, label x = label y := by
  classical
  let B₀ := A.filter (fun x => label x = false)
  let B₁ := A.filter (fun x => label x ≠ false)
  have hsum : B₀.card + B₁.card = A.card := by
    exact Finset.card_filter_add_card_filter_not (fun x => label x = false)
  by_cases h : B₁.card ≤ B₀.card
  · refine ⟨B₀, Finset.filter_subset _ _, ?_, ?_⟩
    · omega
    · intro x hx y hy
      have hx' : label x = false := (Finset.mem_filter.mp hx).2
      have hy' : label y = false := (Finset.mem_filter.mp hy).2
      exact hx'.trans hy'.symm
  · refine ⟨B₁, Finset.filter_subset _ _, ?_, ?_⟩
    · omega
    · intro x hx y hy
      have hx' : label x ≠ false := (Finset.mem_filter.mp hx).2
      have hy' : label y ≠ false := (Finset.mem_filter.mp hy).2
      cases hxv : label x <;> cases hyv : label y <;> simp_all

/-- After choosing `x`, make every triple color indexed by `{u,x}`
constant throughout the remaining reservoir.  The cost is `2 ^ U.card`. -/
theorem stable_reservoir (χ : Finset α → Bool) (x : α) (U S : Finset α) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ 2 ^ U.card * T.card ∧
      ∀ u ∈ U, ∀ z ∈ T, ∀ w ∈ T,
        χ (insert z {u, x}) = χ (insert w {u, x}) := by
  classical
  induction U using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨S, Finset.Subset.rfl, by simp, ?_⟩
    simp
  | @insert u U hu ih =>
    obtain ⟨A, hAS, hhalf, hconstant⟩ :=
      large_label_class S (fun z => χ (insert z {u, x}))
    obtain ⟨T, hTA, hbound, hstable⟩ := ih A
    refine ⟨T, hTA.trans hAS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu, pow_succ]
      calc
        S.card ≤ 2 * A.card := hhalf
        _ ≤ 2 * (2 ^ U.card * T.card) := Nat.mul_le_mul_left _ hbound
        _ = (2 ^ U.card * 2) * T.card := by ring
    · intro v hv z hz w hw
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hconstant z (hTA hz) w (hTA hw)
      · exact hstable v hv z hz w hw

/-- A set of selected vertices and a disjoint live reservoir.  The first
invariant gives the pair-determined colors on the reservoir; the second
says every selected triple has the color of one of its pairs linked to any
remaining reservoir point. -/
structure Frame (χ : Finset α → Bool) (V U S : Finset α) : Prop where
  picked_in : U ⊆ V
  available_in : S ⊆ V
  disjoint : Disjoint U S
  triple_stable : ∀ e ⊆ U, e.card = 2 → ∀ z ∈ S, ∀ w ∈ S,
    χ (insert z e) = χ (insert w e)
  triple_internal : ∀ e ⊆ U, e.card = 3 → ∀ z ∈ S,
    ∃ p ⊆ e, p.card = 2 ∧ χ e = χ (insert z p)

/-- Before selecting any vertex, the invariants hold vacuously. -/
theorem frame_empty (χ : Finset α → Bool) (V : Finset α) :
    Frame χ V ∅ V := by
  refine ⟨by simp, Finset.Subset.rfl, by simp, ?_, ?_⟩
  · intro e he hc
    have he' : e = ∅ := Finset.subset_empty.mp he
    simp [he'] at hc
  · intro e he hc
    have he' : e = ∅ := Finset.subset_empty.mp he
    simp [he'] at hc

/-- Select `x` and replace the live reservoir by the stabilized subset `T`. -/
theorem frame_add {χ : Finset α → Bool} {V U S T : Finset α} {x : α}
    (h : Frame χ V U S) (hx : x ∈ S) (hT : T ⊆ S.erase x)
    (hnew : ∀ u ∈ U, ∀ z ∈ T, ∀ w ∈ T,
      χ (insert z {u, x}) = χ (insert w {u, x})) :
    Frame χ V (insert x U) T := by
  classical
  have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
  have hxU : x ∉ U := fun hxU' => (Finset.disjoint_left.mp h.disjoint hxU') hx
  have hxT : x ∉ T := fun hxT' => (Finset.mem_erase.mp (hT hxT')).1 rfl
  refine ⟨?_, hTS.trans h.available_in, ?_, ?_, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨h.available_in hx, h.picked_in⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hat
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hxT hat
    · exact (Finset.disjoint_left.mp h.disjoint ha) (hTS hat)
  · intro e he hecard z hz w hw
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
    have ha : a ∈ insert x U := he (by simp)
    have hb : b ∈ insert x U := he (by simp)
    rcases Finset.mem_insert.mp ha with hax | ha
    · subst a
      rcases Finset.mem_insert.mp hb with hbx | hb
      · subst b
        exact (hab rfl).elim
      · have heq : ({x, b} : Finset α) = {b, x} := by ext t; simp [or_comm]
        rw [heq]
        exact hnew b hb z hz w hw
    · rcases Finset.mem_insert.mp hb with hbx | hb
      · subst b
        exact hnew a ha z hz w hw
      · have habU : ({a, b} : Finset α) ⊆ U := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        exact h.triple_stable {a, b} habU (by simp [hab]) z (hTS hz) w (hTS hw)
  · intro e he hecard z hz
    by_cases hxe : x ∈ e
    · have hpU : e.erase x ⊆ U := by
        intro a ha
        have ha' := Finset.mem_erase.mp ha
        rcases Finset.mem_insert.mp (he ha'.2) with hax | haU
        · exact (ha'.1 hax).elim
        · exact haU
      have hp : (e.erase x).card = 2 := by
        have hcnt := Finset.card_erase_add_one hxe
        omega
      refine ⟨e.erase x, Finset.erase_subset _ _, hp, ?_⟩
      have hh := h.triple_stable (e.erase x) hpU hp x hx z (hTS hz)
      simpa only [Finset.insert_erase hxe] using hh
    · have heU : e ⊆ U := by
        intro a ha
        rcases Finset.mem_insert.mp (he ha) with hax | haU
        · subst a
          exact (hxe ha).elim
        · exact haU
      exact h.triple_internal e heU hecard z (hTS hz)

/-- Iterated canonical selection.  If `r` is the target number of selected
vertices and `k` selections remain, `2^(r*k)` is a convenient potential.
At the current step the actual refinement cost is only `2^U.card`.  Because
`U.card + k ≤ r`, the potential pays this cost and the deleted vertex and
leaves a nonempty reservoir at the end. -/
theorem grow_frame (χ : Finset α → Bool) (V : Finset α) (r : ℕ) :
    ∀ k : ℕ, ∀ U S : Finset α, Frame χ V U S → U.card + k ≤ r →
      2 ^ (r * k) ≤ S.card →
      ∃ U' S' : Finset α, Frame χ V U' S' ∧
        U'.card = U.card + k ∧ S'.Nonempty := by
  intro k
  induction k with
  | zero =>
    intro U S h _ hsize
    refine ⟨U, S, h, by simp, ?_⟩
    apply Finset.card_pos.mp
    simpa using hsize
  | succ k ih =>
    intro U S h hroom hsize
    have hpos : 0 < S.card := lt_of_lt_of_le (by positivity) hsize
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨T, hT, hbound, hstable⟩ := stable_reservoir χ x U (S.erase x)
    have hexp : U.card + 1 + r * k ≤ r * (k + 1) := by nlinarith
    have hfactor : 2 * (2 ^ U.card * 2 ^ (r * k)) ≤ 2 ^ (r * (k + 1)) := by
      calc
        2 * (2 ^ U.card * 2 ^ (r * k)) = 2 ^ (U.card + 1 + r * k) := by
          rw [pow_add, pow_succ]
          ring
        _ ≤ 2 ^ (r * (k + 1)) := Nat.pow_le_pow_right (by omega) hexp
    have hpotpos : 0 < 2 ^ U.card * 2 ^ (r * k) := by positivity
    have hcount := Finset.card_erase_add_one hx
    have herase : 2 ^ U.card * 2 ^ (r * k) ≤ (S.erase x).card := by
      have hh := hfactor.trans hsize
      omega
    have hTsize : 2 ^ (r * k) ≤ T.card :=
      Nat.le_of_mul_le_mul_left (herase.trans hbound) (by positivity)
    have hxU : x ∉ U := fun hxU' => (Finset.disjoint_left.mp h.disjoint hxU') hx
    have hcard : (insert x U).card = U.card + 1 := by simp [hxU]
    obtain ⟨U', S', hframe, hcard', hnon⟩ :=
      ih (insert x U) T (frame_add h hx hT hstable) (by omega) hTsize
    refine ⟨U', S', hframe, ?_, hnon⟩
    omega

/-- A monochromatic graph set on the selected vertices extends by a final
reservoir point to a monochromatic 3-uniform set. -/
theorem frame_finish {χ : Finset α → Bool} {V U S B : Finset α} {z : α} {b : Bool}
    (h : Frame χ V U S) (hz : z ∈ S) (hBU : B ⊆ U)
    (hmono : ∀ e ⊆ B, e.card = 2 → χ (insert z e) = b) :
    (∀ e ⊆ insert z B, e.card = 3 → χ e = b) := by
  classical
  intro e he hecard
  by_cases hze : z ∈ e
  · have hpB : e.erase z ⊆ B := by
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      rcases Finset.mem_insert.mp (he hu'.2) with huz | huB
      · exact (hu'.1 huz).elim
      · exact huB
    have hp : (e.erase z).card = 2 := by
      have hcnt := Finset.card_erase_add_one hze
      omega
    have hh := hmono (e.erase z) hpB hp
    simpa only [Finset.insert_erase hze] using hh
  · have heB : e ⊆ B := by
      intro u hu
      rcases Finset.mem_insert.mp (he hu) with huz | huB
      · subst u
        exact (hze hu).elim
      · exact huB
    obtain ⟨p, hp, hpcard, heq⟩ := h.triple_internal e (heB.trans hBU) hecard z hz
    exact heq.trans (hmono p (hp.trans heB) hpcard)

/-- Canonical selection followed by the Erdős–Szekeres graph bound.  Starting
with `2^((4^n)^2)` vertices, one obtains `n+1` monochromatic vertices. -/
theorem canonical_arrow_succ {m : ℕ} (χ : Finset (Fin m) → Bool)
    (V : Finset (Fin m)) (n : ℕ)
    (hsize : 2 ^ (4 ^ n * 4 ^ n) ≤ V.card) :
    ∃ X ⊆ V, X.card = n + 1 ∧ ∃ b : Bool,
      ∀ e ⊆ X, e.card = 3 → χ e = b := by
  classical
  let r : ℕ := 4 ^ n
  have hsize' : 2 ^ (r * r) ≤ V.card := by simpa [r] using hsize
  obtain ⟨U, S, hframe, hcard, hnon⟩ :=
    grow_frame χ V r r ∅ V (frame_empty χ V) (by simp) hsize'
  have hUcard : U.card = r := by simpa using hcard
  have hbin : Nat.choose (n + n) n ≤ 4 ^ n := by
    simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow n
  have hU : Nat.choose (n + n) n ≤ U.card := by simpa [hUcard, r] using hbin
  obtain ⟨z, hz⟩ := hnon
  have hzU : z ∉ U := fun hzU' => (Finset.disjoint_left.mp hframe.disjoint hzU') hz
  let gc : Finset (Fin m) → Bool := fun p => χ (insert z p)
  have hg := Combinatorics.Diagonal.hasRamseyProperty_choose n n gc U hU
  have hgraph : ∃ B ⊆ U, B.card = n ∧ ∃ b : Bool,
      ∀ p ⊆ B, p.card = 2 → χ (insert z p) = b := by
    rcases hg with ⟨B, hBU, hBcard, hmono⟩ | ⟨B, hBU, hBcard, hmono⟩
    · exact ⟨B, hBU, hBcard, false, hmono⟩
    · exact ⟨B, hBU, hBcard, true, hmono⟩
  obtain ⟨B, hBU, hBcard, b, hmono⟩ := hgraph
  have hzB : z ∉ B := fun hzB' => hzU (hBU hzB')
  refine ⟨insert z B, ?_, ?_, b, frame_finish hframe hz hBU hmono⟩
  · exact Finset.insert_subset_iff.mpr ⟨hframe.available_in hz, hBU.trans hframe.picked_in⟩
  · rw [Finset.card_insert_of_notMem hzB, hBcard]

/-- The same threshold also forces a set of exactly `n` vertices. -/
theorem canonical_arrow {m : ℕ} (χ : Finset (Fin m) → Bool)
    (V : Finset (Fin m)) (n : ℕ)
    (hsize : 2 ^ (4 ^ n * 4 ^ n) ≤ V.card) :
    ∃ X ⊆ V, X.card = n ∧ ∃ b : Bool,
      ∀ e ⊆ X, e.card = 3 → χ e = b := by
  obtain ⟨Y, hYV, hYcard, b, hmono⟩ := canonical_arrow_succ χ V n hsize
  obtain ⟨X, hXY, hXcard⟩ := Finset.exists_subset_card_eq (s := Y) (by omega : n ≤ Y.card)
  exact ⟨X, hXY.trans hYV, hXcard, b, fun e he hc => hmono e (he.trans hXY) hc⟩

/-- The canonical construction gives an explicit natural-number upper bound
for the `(n+1)`-vertex 3-uniform diagonal Ramsey number. -/
theorem hypergraphRamsey_three_succ_le_raw (n : ℕ) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤ 2 ^ (4 ^ n * 4 ^ n) := by
  have hmem : 2 ^ (4 ^ n * 4 ^ n) ∈ {m | ∀ (χ : Finset (Fin m) → Bool),
      ∃ X : Finset (Fin m), X.card = n + 1 ∧ ∃ b : Bool,
        ∀ e : Finset (Fin m), e ⊆ X → e.card = 3 → χ e = b} := by
    intro χ
    obtain ⟨X, _, hcard, b, hmono⟩ := canonical_arrow_succ χ Finset.univ n (by simp)
    exact ⟨X, hcard, b, hmono⟩
  exact Nat.sInf_le hmem

/-- The same bound, without the extra selected vertex. -/
theorem hypergraphRamsey_three_le_raw (n : ℕ) :
    Combinatorics.hypergraphRamsey 3 n ≤ 2 ^ (4 ^ n * 4 ^ n) := by
  have hmem : 2 ^ (4 ^ n * 4 ^ n) ∈ {m | ∀ (χ : Finset (Fin m) → Bool),
      ∃ X : Finset (Fin m), X.card = n ∧ ∃ b : Bool,
        ∀ e : Finset (Fin m), e ⊆ X → e.card = 3 → χ e = b} := by
    intro χ
    obtain ⟨X, _, hcard, b, hmono⟩ := canonical_arrow χ Finset.univ n (by simp)
    exact ⟨X, hcard, b, hmono⟩
  exact Nat.sInf_le hmem

/-- Rewrite the exponent in the familiar doubly exponential form. -/
theorem exponent_identity (n : ℕ) : 4 ^ n * 4 ^ n = (2 : ℕ) ^ (4 * n) := by
  calc
    4 ^ n * 4 ^ n = ((4 : ℕ) ^ n) ^ 2 := by ring
    _ = 4 ^ (n * 2) := by rw [pow_mul]
    _ = (2 ^ 2) ^ (n * 2) := by norm_num
    _ = 2 ^ (2 * (n * 2)) := (pow_mul 2 2 (n * 2)).symm
    _ = 2 ^ (4 * n) := by congr 1; omega

/-- An Erdős–Rado upper bound, in a slightly stronger form than requested. -/
theorem hypergraphRamsey_three_le_double_exp (n : ℕ) :
    Combinatorics.hypergraphRamsey 3 n ≤ 2 ^ (2 ^ (4 * n)) := by
  simpa only [exponent_identity] using hypergraphRamsey_three_le_raw n

/-- The last reservoir vertex also yields the following shifted bound. -/
theorem hypergraphRamsey_three_succ_le_double_exp (n : ℕ) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤ 2 ^ (2 ^ (4 * n)) := by
  simpa only [exponent_identity] using hypergraphRamsey_three_succ_le_raw n

/-- The requested form holds with the explicit constant `C = 4`. -/
theorem hypergraphRamsey_three_le_explicit (n : ℕ) :
    Combinatorics.hypergraphRamsey 3 n ≤ 2 ^ (2 ^ (4 * n + 4)) := by
  exact (hypergraphRamsey_three_le_double_exp n).trans
    (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms stable_reservoir
#print axioms grow_frame
#print axioms canonical_arrow_succ
#print axioms hypergraphRamsey_three_succ_le_double_exp
#print axioms hypergraphRamsey_three_le_double_exp
#print axioms hypergraphRamsey_three_le_explicit

end Erdos564.CanonicalUpperNew
