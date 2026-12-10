import FormalConjecturesUtil

/-!
# Witness bridges for the original hypergraph Ramsey number

This file does not import `Submission.Spec` and does not prove Erdős Problem 564.
The installed Mathlib has no general finite hypergraph Ramsey theorem. We reuse the
project's proved `Combinatorics.Diagonal.hasRamseyProperty_choose` to prove finite
three-uniform Ramsey by induction on off-diagonal target sizes, using vertex links.
Consequently all three-uniform interfaces below have no nonemptiness hypothesis.
For arbitrary uniformity, nonemptiness remains explicit or is supplied by an upper
witness. We also handle `n ≤ r`, `r = 0`, and `r = 2` unconditionally.
-/

set_option autoImplicit false

namespace RamseyFoundations

open Combinatorics Filter

/-- All `r`-edges in `S` have a common Boolean color, including vacuous cases. -/
def Monochromatic {m : ℕ} (r : ℕ) (c : Finset (Fin m) → Bool)
    (S : Finset (Fin m)) : Prop :=
  ∃ b : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = b

/-- The property used verbatim in the defining infimum of `hypergraphRamsey`. -/
def RamseyProperty (r n m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧ Monochromatic r c S

/-- The original defining set, without changing the original Ramsey number. -/
def RamseySet (r n : ℕ) : Set ℕ := {m | RamseyProperty r n m}

/-- A finite coloring with no monochromatic `n`-set. -/
def Avoids {m : ℕ} (r n : ℕ) (c : Finset (Fin m) → Bool) : Prop :=
  ∀ S : Finset (Fin m), S.card = n → ¬ Monochromatic r c S

theorem hypergraphRamsey_eq_sInf (r n : ℕ) :
    hypergraphRamsey r n = sInf (RamseySet r n) := rfl

theorem Monochromatic.mono {r m : ℕ} {c : Finset (Fin m) → Bool}
    {S T : Finset (Fin m)} (h : Monochromatic r c S) (hTS : T ⊆ S) :
    Monochromatic r c T := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun e he hcard => hb e (he.trans hTS) hcard⟩

/-- The finite Ramsey property is downward closed in the desired clique size. -/
theorem RamseyProperty.anti_n {r n N m : ℕ} (h : RamseyProperty r N m)
    (hn : n ≤ N) : RamseyProperty r n m := by
  intro c
  obtain ⟨S, hS, hmono⟩ := h c
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (hn.trans_eq hS.symm)
  exact ⟨T, hT, hmono.mono hTS⟩

/-- Pull a coloring back along the inclusion `Fin m ↪ Fin M`. -/
theorem RamseyProperty.mono_m {r n m M : ℕ} (h : RamseyProperty r n m)
    (hm : m ≤ M) : RamseyProperty r n M := by
  intro c
  let f : Fin m ↪ Fin M := Fin.castLEEmb hm
  obtain ⟨S, hS, b, hb⟩ := h (fun e => c (e.map f))
  refine ⟨S.map f, by simpa using hS, b, ?_⟩
  intro e he hcard
  obtain ⟨e', he'S, rfl⟩ := Finset.subset_map_iff.mp he
  exact hb e' he'S (by simpa using hcard)

theorem not_ramseyProperty_iff {r n m : ℕ} :
    ¬ RamseyProperty r n m ↔ ∃ c : Finset (Fin m) → Bool, Avoids r n c := by
  classical
  simp only [RamseyProperty, Avoids, not_forall, not_exists, not_and]

/-- This direction does not require the defining set to be nonempty. -/
theorem hypergraphRamsey_le_of_property {r n U : ℕ} (hU : RamseyProperty r n U) :
    hypergraphRamsey r n ≤ U := Nat.sInf_le hU

theorem hypergraphRamsey_property {r n : ℕ} (hne : (RamseySet r n).Nonempty) :
    RamseyProperty r n (hypergraphRamsey r n) := Nat.sInf_mem hne

theorem le_hypergraphRamsey_of_nonempty {r n : ℕ} (hne : (RamseySet r n).Nonempty) :
    n ≤ hypergraphRamsey r n := Combinatorics.le_hypergraphRamsey r n hne

/-- Only nonemptiness at the larger desired size is needed. -/
theorem hypergraphRamsey_mono {r n N : ℕ} (hn : n ≤ N)
    (hne : (RamseySet r N).Nonempty) :
    hypergraphRamsey r n ≤ hypergraphRamsey r N :=
  hypergraphRamsey_le_of_property ((hypergraphRamsey_property hne).anti_n hn)

theorem hypergraphRamsey_monotone {r : ℕ}
    (hne : ∀ n, (RamseySet r n).Nonempty) : Monotone (hypergraphRamsey r) :=
  fun _ N hn => hypergraphRamsey_mono hn (hne N)

theorem ramseyProperty_iff_le {r n m : ℕ} (hne : (RamseySet r n).Nonempty) :
    RamseyProperty r n m ↔ hypergraphRamsey r n ≤ m := by
  constructor
  · exact hypergraphRamsey_le_of_property
  · exact (hypergraphRamsey_property hne).mono_m

/-- Exact avoidance characterization; valid also at `r = 0` and `n = 0`. -/
theorem lt_hypergraphRamsey_iff {r n m : ℕ} (hne : (RamseySet r n).Nonempty) :
    m < hypergraphRamsey r n ↔ ∃ c : Finset (Fin m) → Bool, Avoids r n c := by
  rw [← not_le, ← ramseyProperty_iff_le hne, not_ramseyProperty_iff]

/-- An unconditional characterization displaying the necessary upper witness explicitly. -/
theorem lt_hypergraphRamsey_iff_witnesses {r n m : ℕ} :
    m < hypergraphRamsey r n ↔
      ∃ U : ℕ, RamseyProperty r n U ∧
        ∃ c : Finset (Fin m) → Bool, Avoids r n c := by
  constructor
  · intro h
    have hne : (RamseySet r n).Nonempty :=
      Nat.nonempty_of_pos_sInf ((Nat.zero_le m).trans_lt h)
    obtain ⟨U, hU⟩ := hne
    exact ⟨U, hU, (lt_hypergraphRamsey_iff ⟨U, hU⟩).mp h⟩
  · rintro ⟨U, hU, c, hc⟩
    exact (lt_hypergraphRamsey_iff ⟨U, hU⟩).mpr ⟨c, hc⟩

/-- No ambient finiteness theorem is hidden in this finite-witness lower-bound bridge. -/
theorem lt_hypergraphRamsey_of_witnesses {r n m U : ℕ}
    (hU : RamseyProperty r n U) {c : Finset (Fin m) → Bool} (hc : Avoids r n c) :
    m < hypergraphRamsey r n := lt_hypergraphRamsey_iff_witnesses.mpr ⟨U, hU, c, hc⟩

theorem ramseyProperty_self (r : ℕ) : RamseyProperty r r r := by
  intro c
  refine ⟨Finset.univ, by simp, c Finset.univ, ?_⟩
  intro e _ he
  have heq : e = Finset.univ := Finset.eq_univ_of_card e (by simpa using he)
  rw [heq]

theorem ramseySet_nonempty_of_le {r n : ℕ} (hn : n ≤ r) :
    (RamseySet r n).Nonempty := ⟨r, (ramseyProperty_self r).anti_n hn⟩

theorem ramseyProperty_of_le {r n : ℕ} (hn : n ≤ r) : RamseyProperty r n n := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · intro c
    refine ⟨Finset.univ, by simp, false, ?_⟩
    intro e _ he
    have hle : e.card ≤ n := by simpa using Finset.card_le_univ e
    omega
  · exact ramseyProperty_self n

theorem hypergraphRamsey_eq_of_le {r n : ℕ} (hn : n ≤ r) :
    hypergraphRamsey r n = n :=
  le_antisymm (hypergraphRamsey_le_of_property (ramseyProperty_of_le hn))
    (le_hypergraphRamsey_of_nonempty (ramseySet_nonempty_of_le hn))

theorem ramseyProperty_zero (n : ℕ) : RamseyProperty 0 n n := by
  intro c
  refine ⟨Finset.univ, by simp, c ∅, ?_⟩
  intro e _ he
  rw [Finset.card_eq_zero.mp he]

theorem ramseySet_zero_nonempty (n : ℕ) : (RamseySet 0 n).Nonempty :=
  ⟨n, ramseyProperty_zero n⟩

theorem hypergraphRamsey_zero (n : ℕ) : hypergraphRamsey 0 n = n :=
  le_antisymm (hypergraphRamsey_le_of_property (ramseyProperty_zero n))
    (le_hypergraphRamsey_of_nonempty (ramseySet_zero_nonempty n))

/-- Reuse the existing project theorem, not a new proof of finite graph Ramsey. -/
theorem ramseyProperty_two (n : ℕ) : RamseyProperty 2 n (Nat.choose (n + n) n) := by
  intro c
  have hV : Nat.choose (n + n) n ≤
      (Finset.univ : Finset (Fin (Nat.choose (n + n) n))).card := by simp
  rcases Diagonal.hasRamseyProperty_choose n n c Finset.univ hV with
      ⟨S, _, hS, hmono⟩ | ⟨S, _, hS, hmono⟩
  · exact ⟨S, hS, false, hmono⟩
  · exact ⟨S, hS, true, hmono⟩

theorem ramseySet_two_nonempty (n : ℕ) : (RamseySet 2 n).Nonempty :=
  ⟨Nat.choose (n + n) n, ramseyProperty_two n⟩

theorem hypergraphRamsey_two_monotone : Monotone (hypergraphRamsey 2) :=
  hypergraphRamsey_monotone ramseySet_two_nonempty

/- ## Three-uniform finiteness from the existing finite graph Ramsey theorem -/

/-- Off-diagonal triple Ramsey property inside any sufficiently large finite vertex set. -/
def TripleRamseyProperty (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true)

theorem tripleRamseyProperty_zero_left (t : ℕ) : TripleRamseyProperty 0 0 t := by
  intro m c V _
  refine Or.inl ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  intro e he hcard
  have : e = ∅ := Finset.subset_empty.mp he
  simp [this] at hcard

theorem tripleRamseyProperty_zero_right (s : ℕ) : TripleRamseyProperty 0 s 0 := by
  intro m c V _
  refine Or.inr ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  intro e he hcard
  have : e = ∅ := Finset.subset_empty.mp he
  simp [this] at hcard

/-- A monochromatic triple clique extends if all pairs in its vertex link match. -/
theorem monochromatic_triples_insert {m : ℕ} {c : Finset (Fin m) → Bool}
    {S : Finset (Fin m)} {v : Fin m} {b : Bool}
    (hS : ∀ e ⊆ S, e.card = 3 → c e = b)
    (hlink : ∀ e ⊆ S, e.card = 2 → c (insert v e) = b) :
    ∀ e ⊆ insert v S, e.card = 3 → c e = b := by
  intro e he hcard
  by_cases hv : v ∈ e
  · have hsub : e.erase v ⊆ S := by
      intro x hx
      obtain ⟨hxv, hxe⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (he hxe)).resolve_left hxv
    have hcard' : (e.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    simpa only [Finset.insert_erase hv] using hlink (e.erase v) hsub hcard'
  · apply hS e _ hcard
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with rfl | hxS
    · exact (hv hx).elim
    · exact hxS

/-- Link at a vertex, use graph Ramsey, then use one of the two smaller triple targets. -/
theorem TripleRamseyProperty.step {Ns Nt s t : ℕ}
    (hs : TripleRamseyProperty Ns s (t + 1))
    (ht : TripleRamseyProperty Nt (s + 1) t) :
    TripleRamseyProperty
      (Nat.choose (max Ns Nt + max Ns Nt) (max Ns Nt) + 1) (s + 1) (t + 1) := by
  intro m c V hV
  have hpos : 0 < V.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hlarge : Nat.choose (max Ns Nt + max Ns Nt) (max Ns Nt) ≤ (V.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  rcases Diagonal.hasRamseyProperty_choose (max Ns Nt) (max Ns Nt)
      (fun e => c (insert v e)) (V.erase v) hlarge with
      ⟨L, hLV, hLcard, hlink⟩ | ⟨L, hLV, hLcard, hlink⟩
  · have hNs : Ns ≤ L.card := by rw [hLcard]; exact le_max_left _ _
    rcases hs c L hNs with ⟨S, hSL, hScard, hS⟩ | ⟨S, hSL, hScard, hS⟩
    · have hvS : v ∉ S := fun hvS => (Finset.mem_erase.mp (hLV (hSL hvS))).1 rfl
      refine Or.inl ⟨insert v S, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hv (hSL.trans (hLV.trans (Finset.erase_subset _ _)))
      · rw [Finset.card_insert_of_notMem hvS, hScard]
      · exact monochromatic_triples_insert hS (fun e he hc => hlink e (he.trans hSL) hc)
    · exact Or.inr ⟨S, hSL.trans (hLV.trans (Finset.erase_subset _ _)), hScard, hS⟩
  · have hNt : Nt ≤ L.card := by rw [hLcard]; exact le_max_right _ _
    rcases ht c L hNt with ⟨S, hSL, hScard, hS⟩ | ⟨S, hSL, hScard, hS⟩
    · exact Or.inl ⟨S, hSL.trans (hLV.trans (Finset.erase_subset _ _)), hScard, hS⟩
    · have hvS : v ∉ S := fun hvS => (Finset.mem_erase.mp (hLV (hSL hvS))).1 rfl
      refine Or.inr ⟨insert v S, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hv (hSL.trans (hLV.trans (Finset.erase_subset _ _)))
      · rw [Finset.card_insert_of_notMem hvS, hScard]
      · exact monochromatic_triples_insert hS (fun e he hc => hlink e (he.trans hSL) hc)

/-- Finite two-color triple Ramsey, with no assumption about the defining infimum. -/
theorem exists_tripleRamseyProperty : ∀ s t : ℕ, ∃ N, TripleRamseyProperty N s t := by
  intro s
  induction s with
  | zero =>
    intro t
    exact ⟨0, tripleRamseyProperty_zero_left t⟩
  | succ s ih =>
    intro t
    induction t with
    | zero => exact ⟨0, tripleRamseyProperty_zero_right (s + 1)⟩
    | succ t iht =>
      obtain ⟨Ns, hs⟩ := ih (t + 1)
      obtain ⟨Nt, ht⟩ := iht
      exact ⟨_, hs.step ht⟩

/-- The original defining set for `hypergraphRamsey 3 n` is nonempty for every `n`. -/
theorem ramseySet_three_nonempty (n : ℕ) : (RamseySet 3 n).Nonempty := by
  obtain ⟨N, hN⟩ := exists_tripleRamseyProperty n n
  refine ⟨N, ?_⟩
  intro c
  rcases hN c Finset.univ (by simp) with ⟨S, _, hS, hc⟩ | ⟨S, _, hS, hc⟩
  · exact ⟨S, hS, false, hc⟩
  · exact ⟨S, hS, true, hc⟩

/-- Same statement as nonemptiness, unfolded to match the original definition literally. -/
theorem hypergraphRamsey_three_defining_set_nonempty (n : ℕ) :
    {m : ℕ | ∀ c : Finset (Fin m) → Bool,
      ∃ S : Finset (Fin m), S.card = n ∧
        ∃ b : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = b}.Nonempty :=
  ramseySet_three_nonempty n

theorem hypergraphRamsey_three_property (n : ℕ) :
    RamseyProperty 3 n (hypergraphRamsey 3 n) :=
  hypergraphRamsey_property (ramseySet_three_nonempty n)

theorem le_hypergraphRamsey_three (n : ℕ) : n ≤ hypergraphRamsey 3 n :=
  le_hypergraphRamsey_of_nonempty (ramseySet_three_nonempty n)

theorem hypergraphRamsey_three_monotone : Monotone (hypergraphRamsey 3) :=
  hypergraphRamsey_monotone ramseySet_three_nonempty

theorem ramseyProperty_three_iff_le {n m : ℕ} :
    RamseyProperty 3 n m ↔ hypergraphRamsey 3 n ≤ m :=
  ramseyProperty_iff_le (ramseySet_three_nonempty n)

theorem lt_hypergraphRamsey_three_iff {n m : ℕ} :
    m < hypergraphRamsey 3 n ↔ ∃ c : Finset (Fin m) → Bool, Avoids 3 n c :=
  lt_hypergraphRamsey_iff (ramseySet_three_nonempty n)

/-- Exact avoidance characterization with no auxiliary predicates or hypotheses. -/
theorem lt_hypergraphRamsey_three_iff_no_monochromatic {n m : ℕ} :
    m < hypergraphRamsey 3 n ↔ ∃ c : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = n →
        ¬ ∃ b : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = b :=
  lt_hypergraphRamsey_three_iff

/-- Cast the sharp integer lower bound `m + 1 ≤ R` into a real bound. -/
theorem real_le_hypergraphRamsey_of_avoids {r n m : ℕ} {x : ℝ}
    (hne : (RamseySet r n).Nonempty) {c : Finset (Fin m) → Bool}
    (hc : Avoids r n c) (hx : x ≤ (m : ℝ) + 1) :
    x ≤ (hypergraphRamsey r n : ℝ) := by
  have hnat : m + 1 ≤ hypergraphRamsey r n :=
    (lt_hypergraphRamsey_iff hne).mpr ⟨c, hc⟩
  have hreal : (m : ℝ) + 1 ≤ (hypergraphRamsey r n : ℝ) := by exact_mod_cast hnat
  exact hx.trans hreal

theorem real_le_hypergraphRamsey_of_witnesses {r n m U : ℕ} {x : ℝ}
    (hU : RamseyProperty r n U) {c : Finset (Fin m) → Bool}
    (hc : Avoids r n c) (hx : x ≤ (m : ℝ) + 1) :
    x ≤ (hypergraphRamsey r n : ℝ) :=
  real_le_hypergraphRamsey_of_avoids ⟨U, hU⟩ hc hx

/-- The exact real expression in the original problem, from explicit finite witnesses. -/
theorem doubleExp_le_of_witnesses {n m U : ℕ} {a : ℝ}
    (hU : RamseyProperty 3 n U) {c : Finset (Fin m) → Bool}
    (hc : Avoids 3 n c) (hsize : (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (m : ℝ) + 1) :
    (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ) :=
  real_le_hypergraphRamsey_of_witnesses hU hc hsize

/-- A conditional interface, not a solution: all substantial coloring bounds are hypotheses. -/
theorem original_inequality_of_eventual_witnesses {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∃ U m : ℕ, RamseyProperty 3 n U ∧
      ∃ c : Finset (Fin m) → Bool, Avoids 3 n c ∧
        (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (m : ℝ) + 1) :
    ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ) := by
  refine ⟨a, ha, h.mono ?_⟩
  rintro n ⟨U, m, hU, c, hc, hsize⟩
  exact doubleExp_le_of_witnesses hU hc hsize

/-- For triples, a lower coloring witness alone now suffices. -/
theorem lt_hypergraphRamsey_three_of_avoids {n m : ℕ}
    {c : Finset (Fin m) → Bool} (hc : Avoids 3 n c) : m < hypergraphRamsey 3 n :=
  lt_hypergraphRamsey_three_iff.mpr ⟨c, hc⟩

theorem real_le_hypergraphRamsey_three_of_avoids {n m : ℕ} {x : ℝ}
    {c : Finset (Fin m) → Bool} (hc : Avoids 3 n c) (hx : x ≤ (m : ℝ) + 1) :
    x ≤ (hypergraphRamsey 3 n : ℝ) :=
  real_le_hypergraphRamsey_of_avoids (ramseySet_three_nonempty n) hc hx

/-- No upper witness or unproved finiteness assumption is needed. -/
theorem doubleExp_le_of_avoids {n m : ℕ} {a : ℝ}
    {c : Finset (Fin m) → Bool} (hc : Avoids 3 n c)
    (hsize : (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (m : ℝ) + 1) :
    (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ) :=
  real_le_hypergraphRamsey_three_of_avoids hc hsize

/-- Sufficient finite-coloring input for the exact original real inequality.
The construction of such colorings at this scale is NOT supplied by this theorem. -/
theorem original_inequality_of_eventual_avoiding {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∃ c : Finset (Fin m) → Bool,
      Avoids 3 n c ∧ (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (m : ℝ) + 1) :
    ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ) := by
  refine ⟨a, ha, h.mono ?_⟩
  rintro n ⟨m, c, hc, hsize⟩
  exact doubleExp_le_of_avoids hc hsize

/-- Sharp rounding: the witness size for a positive real lower bound is `ceil x - 1`. -/
theorem real_le_hypergraphRamsey_three_iff {n : ℕ} {x : ℝ} (hx : 0 < x) :
    x ≤ (hypergraphRamsey 3 n : ℝ) ↔
      ∃ c : Finset (Fin (⌈x⌉₊ - 1)) → Bool, Avoids 3 n c := by
  rw [← Nat.ceil_le, ← lt_hypergraphRamsey_three_iff]
  have hceil : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  omega

/-- Exact pointwise reduction to finite avoidance at the rounded double-exponential scale. -/
theorem doubleExp_le_iff_avoiding {n : ℕ} {a : ℝ} :
    (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ) ↔
      ∃ c : Finset (Fin (⌈(2 : ℝ) ^ (2 : ℝ) ^ (a * n)⌉₊ - 1)) → Bool,
        Avoids 3 n c :=
  real_le_hypergraphRamsey_three_iff (Real.rpow_pos_of_pos (by norm_num) _)

/-- Dual sharp-rounding bridge: a finite universal coloring property certifies
that the Ramsey number is strictly below a given positive real number. -/
theorem real_hypergraphRamsey_three_lt_iff {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (hypergraphRamsey 3 n : ℝ) < x ↔
      RamseyProperty 3 n (⌈x⌉₊ - 1) := by
  classical
  rw [← not_le, real_le_hypergraphRamsey_three_iff hx,
    ← not_ramseyProperty_iff, not_not]

/-- Exact finite-upper-witness reformulation of the negation of the conjecture.
This is an equivalence only: neither side is asserted or assumed as an axiom. -/
theorem no_double_exponential_lower_bound_iff :
    (¬ ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (a * n) ≤ (hypergraphRamsey 3 n : ℝ)) ↔
    ∀ a : ℝ, 0 < a → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      RamseyProperty 3 n (⌈(2 : ℝ) ^ (2 : ℝ) ^ (a * n)⌉₊ - 1) := by
  classical
  constructor
  · intro h a ha N
    by_contra hh
    apply h
    refine ⟨a, ha, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    by_contra hbound
    have hx : 0 < (2 : ℝ) ^ (2 : ℝ) ^ (a * n) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact hh ⟨n, hn, (real_hypergraphRamsey_three_lt_iff hx).mp
      (lt_of_not_ge hbound)⟩
  · rintro h ⟨a, ha, hbound⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
    obtain ⟨n, hn, hprop⟩ := h a ha N
    have hx : 0 < (2 : ℝ) ^ (2 : ℝ) ^ (a * n) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact (not_lt_of_ge (hN n hn))
      ((real_hypergraphRamsey_three_lt_iff hx).mpr hprop)

end RamseyFoundations
