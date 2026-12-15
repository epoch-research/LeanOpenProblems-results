import Submission.Ostmann97.Core97Segmented

/-!
# Semantic bridge for the finite obstruction at 97

The DIMACS proof is an untrusted input: `finiteCNF_unsat` is a Lean proof of
unsatisfiability of the *Lean-defined* formula. This file builds a valuation
from genuine sets and proves that it satisfies each type of clause. All prime
and candidate labels are checked in `Arithmetic97`.
-/

open scoped Pointwise
open Sat

namespace Ostmann97

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Interpret the SAT variables as actual membership, missing residues, and
candidate representations. Selectors describe genuine pairs, not arbitrary
assertions. -/
def valuation (A B : Set ℕ) (r s : ℕ) (k : ℕ) : Prop :=
  if k < 750 then 2*k ∈ A
  else if k < 2250 then k-750 ∈ B
  else if k < 2347 then k-2250 = r
  else if k < 2444 then k-2347 = s
  else let c := k-2444
       c%1500 ≤ c/1500 ∧ c/1500-c%1500 ∈ A ∧ c%1500 ∈ B

lemma val_A (A B : Set ℕ) (r s i : ℕ) (hi : i < 750) :
    valuation A B r s (idA i) ↔ 2*i ∈ A := by
  simp [valuation, idA, hi]

lemma val_B (A B : Set ℕ) (r s b : ℕ) (hb : b < 1500) :
    valuation A B r s (idB b) ↔ b ∈ B := by
  have h1 : ¬ 750+b < 750 := by omega
  have h2 : 750+b < 2250 := by omega
  simp [valuation, idB, h1, h2]

lemma val_AH (A B : Set ℕ) (r s t : ℕ) (ht : t < 97) :
    valuation A B r s (idAH t) ↔ t = r := by
  have h1 : ¬ 2250+t < 750 := by omega
  have h2 : ¬ 2250+t < 2250 := by omega
  have h3 : 2250+t < 2347 := by omega
  simp [valuation, idAH, h1, h2, h3]

lemma val_BH (A B : Set ℕ) (r s t : ℕ) (ht : t < 97) :
    valuation A B r s (idBH t) ↔ t = s := by
  have h1 : ¬ 2347+t < 750 := by omega
  have h2 : ¬ 2347+t < 2250 := by omega
  have h3 : ¬ 2347+t < 2347 := by omega
  have h4 : 2347+t < 2444 := by omega
  simp [valuation, idBH, h1, h2, h3, h4]

lemma val_S (A B : Set ℕ) (r s p b : ℕ) (hb : b < 1500) :
    valuation A B r s (idS p b) ↔ b ≤ p ∧ p-b ∈ A ∧ b ∈ B := by
  have h1 : ¬ idS p b < 750 := by dsimp [idS]; omega
  have h2 : ¬ idS p b < 2250 := by dsimp [idS]; omega
  have h3 : ¬ idS p b < 2347 := by dsimp [idS]; omega
  have h4 : ¬ idS p b < 2444 := by dsimp [idS]; omega
  have hd : (idS p b - 2444)/1500 = p := by dsimp [idS]; omega
  have hm : (idS p b - 2444)%1500 = b := by dsimp [idS]; omega
  simp [valuation, h1, h2, h3, h4, hd, hm]

/-- A convenient semantic view of a CNF: all of its clauses hold. -/
def Valid (v : Valuation) (f : List (List Literal)) : Prop :=
  ∀ c ∈ f, v.satisfies c

lemma valid_append {v : Valuation} {f g : List (List Literal)}
    (hf : Valid v f) (hg : Valid v g) : Valid v (f ++ g) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hf c h
  · exact hg c h

lemma valid_single {v : Valuation} {c : List Literal} (h : v.satisfies c) :
    Valid v [c] := by
  intro d hd
  have : d = c := by simpa using hd
  simpa [this] using h

lemma valid_map {α : Type} {v : Valuation} {l : List α} {f : α → List Literal}
    (h : ∀ x ∈ l, v.satisfies (f x)) : Valid v (l.map f) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

lemma valid_flatMap {α : Type} {v : Valuation} {l : List α} {f : α → List (List Literal)}
    (h : ∀ x ∈ l, Valid v (f x)) : Valid v (l.flatMap f) := by
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
  exact h x hx c hc

lemma sat_pos (v : Valuation) (i : ℕ) (hi : v i) :
    v.satisfies [Literal.pos i] := by
  change (¬v i) → False
  exact fun hn => hn hi

lemma sat_neg_neg (v : Valuation) (i j : ℕ) (h : v i → v j → False) :
    v.satisfies [Literal.neg i, Literal.neg j] := by
  exact h

lemma sat_neg_pos (v : Valuation) (i j : ℕ) (h : v i → v j) :
    v.satisfies [Literal.neg i, Literal.pos j] := by
  change v i → (¬v j) → False
  exact fun hi hnj => hnj (h hi)

lemma sat_positive_map {α : Type} (v : Valuation) (l : List α) (f : α → ℕ)
    (x : α) (hx : x ∈ l) (h : v (f x)) :
    v.satisfies (l.map (fun z => Literal.pos (f z))) := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    change (¬v (f y)) → v.satisfies (ys.map (fun z => Literal.pos (f z)))
    intro hny
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hny h).elim
    · exact ih hx

lemma target_spec (p : ℕ) (hp : p ∈ targets) : 97 ≤ p ∧ p ≤ 1499 ∧ p.Prime := by
  have h := (List.all_eq_true.mp checked_targets) p hp
  exact of_decide_eq_true h

lemma candidate_spec (b : ℕ) (hb : b ∈ candidatesB) : b < 1500 ∧ b%2 = 1 := by
  have h := (List.all_eq_true.mp checked_candidates) b hb
  exact of_decide_eq_true h

lemma candidate_complete (b : ℕ) (hb : b < 1500) (hodd : b%2=1)
    (h3 : b%3≠0) (hprime : b < 97 ∨ b.Prime) : b ∈ candidatesB :=
  checked_candidates_complete ⟨b, hb⟩ ⟨hodd, h3, hprime⟩

lemma flag_of_prime (n : ℕ) (hn : n < 2998) (hp : n.Prime) : primeFlag n = true := by
  rw [checked_primeMask ⟨n, hn⟩]
  simp [hp]

/-- A genuine normalized grid satisfies the reflected CNF. -/
theorem genuine_grid_valid (A B : Set ℕ) (r s : ℕ)
    (hr : r < 97) (hs : s < 97)
    (ha0 : 0 ∈ A)
    (ha_even : ∀ a ∈ A, a ≤ 1499 → a%2 = 0)
    (hb_odd : ∀ b ∈ B, b ≤ 1499 → b%2 = 1)
    (ha_hole : ∀ a ∈ A, a ≤ 1498 → a%97 ≠ r)
    (hb_hole : ∀ b ∈ B, b ≤ 1499 → b%97 ≠ s)
    (hmod3 : ∀ a ∈ A, ∀ b ∈ B, a ≤ 1498 → b ≤ 1499 → (a+b)%3 ≠ 0)
    (hprime : ∀ a ∈ A, ∀ b ∈ B, a ≤ 1498 → b ≤ 1499 → 97 ≤ a+b → (a+b).Prime)
    (hcover : ∀ p ∈ targets, p ∈ (A+B : Set ℕ)) :
    Valid (valuation A B r s) finiteCNF := by
  let v : Valuation := valuation A B r s
  have hunit : Valid v [[Literal.pos (idA 0)]] := by
    apply valid_single
    apply sat_pos
    apply (val_A A B r s 0 (by omega)).mpr
    simpa using ha0
  have hArange : Valid v [(List.range 97).map (fun t => Literal.pos (idAH t))] := by
    apply valid_single
    apply sat_positive_map v (List.range 97) idAH r (List.mem_range.mpr hr)
    exact (val_AH A B r s r hr).mpr rfl
  have hAexcl : Valid v ((List.range 750).map
      (fun i => [Literal.neg (idAH ((2*i)%97)), Literal.neg (idA i)])) := by
    apply valid_map
    intro i hi
    have hi : i < 750 := List.mem_range.mp hi
    apply sat_neg_neg
    intro hh ha
    have ht : (2*i)%97 < 97 := Nat.mod_lt _ (by omega)
    have hh' := (val_AH A B r s ((2*i)%97) ht).mp hh
    have ha' := (val_A A B r s i hi).mp ha
    exact ha_hole (2*i) ha' (by omega) hh'
  have hBrange : Valid v [(List.range 97).map (fun t => Literal.pos (idBH t))] := by
    apply valid_single
    apply sat_positive_map v (List.range 97) idBH s (List.mem_range.mpr hs)
    exact (val_BH A B r s s hs).mpr rfl
  have hBexcl : Valid v (candidatesB.map
      (fun b => [Literal.neg (idBH (b%97)), Literal.neg (idB b)])) := by
    apply valid_map
    intro b hb
    have hb_lt := (candidate_spec b hb).1
    apply sat_neg_neg
    intro hh hbb
    have ht : b%97 < 97 := Nat.mod_lt _ (by omega)
    have hh' := (val_BH A B r s (b%97) ht).mp hh
    have hb' := (val_B A B r s b hb_lt).mp hbb
    exact hb_hole b hb' (by omega) hh'
  have hbad : Valid v ((List.range 750).flatMap (fun i =>
      (candidatesB.filter (fun b => forbidden (2*i+b))).map
        (fun b => [Literal.neg (idA i), Literal.neg (idB b)]))) := by
    apply valid_flatMap
    intro i hi
    have hi : i < 750 := List.mem_range.mp hi
    apply valid_map
    intro b hb
    have ⟨hbc, hforbid⟩ := List.mem_filter.mp hb
    have hb_lt := (candidate_spec b hbc).1
    apply sat_neg_neg
    intro hai hbi
    have ha := (val_A A B r s i hi).mp hai
    have hb := (val_B A B r s b hb_lt).mp hbi
    have hnlt : 2*i+b < 2998 := by omega
    have hnonzero := hmod3 (2*i) ha b hb (by omega) (by omega)
    by_cases hlarge : 97 ≤ 2*i+b
    · have hp := hprime (2*i) ha b hb (by omega) (by omega) hlarge
      have hflag := flag_of_prime (2*i+b) hnlt hp
      simp [forbidden, hnonzero, hlarge, hflag] at hforbid
    · simp [forbidden, hnonzero, hlarge] at hforbid
  have hselectors : Valid v (targets.flatMap selections) := by
    apply valid_flatMap
    intro p hp
    have ⟨hp97, hp439, hpprime⟩ := target_spec p hp
    have hpodd : p%2 = 1 := hpprime.eq_two_or_odd.resolve_left (by omega)
    apply valid_append
    · apply valid_flatMap
      intro b hb
      have ⟨hbc, hlebool⟩ := List.mem_filter.mp hb
      have hle : b ≤ p := of_decide_eq_true hlebool
      have ⟨hb_lt, hbodd⟩ := candidate_spec b hbc
      have hidx : (p-b)/2 < 750 := by omega
      have hcoord : 2*((p-b)/2) = p-b := by omega
      change Valid v ([ [Literal.neg (idS p b), Literal.pos (idA ((p-b)/2))] ] ++
        [ [Literal.neg (idS p b), Literal.pos (idB b)] ])
      apply valid_append
      · apply valid_single
        apply sat_neg_pos
        intro hsel
        have hdata := (val_S A B r s p b hb_lt).mp hsel
        apply (val_A A B r s ((p-b)/2) hidx).mpr
        simpa [hcoord] using hdata.2.1
      · apply valid_single
        apply sat_neg_pos
        intro hsel
        have hdata := (val_S A B r s p b hb_lt).mp hsel
        exact (val_B A B r s b hb_lt).mpr hdata.2.2
    · apply valid_single
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hcover p hp)
      have haeven := ha_even a ha (by omega)
      have hbodd := hb_odd b hb (by omega)
      have hb_lt : b < 1500 := by omega
      have hbn3 : b%3 ≠ 0 := by
        have h := hmod3 0 ha0 b hb (by omega) (by omega)
        simpa using h
      have hbprime : b < 97 ∨ b.Prime := by
        by_cases hb97 : b < 97
        · exact Or.inl hb97
        · right
          have h := hprime 0 ha0 b hb (by omega) (by omega) (by omega)
          simpa using h
      have hbcan := candidate_complete b hb_lt hbodd hbn3 hbprime
      have hbpair : b ∈ pairs p := by
        simp [pairs, hbcan, show b ≤ p by omega]
      apply sat_positive_map v (pairs p) (idS p) b hbpair
      apply (val_S A B r s p b hb_lt).mpr
      exact ⟨by omega, by simpa [show p-b=a by omega] using ha, hb⟩
  unfold finiteCNF
  exact valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append hunit hArange) hAexcl) hBrange) hBexcl) hbad) hselectors

/-- The finite, actual-prime obstruction, with no infinite-set assumptions.
Only factor elements up to 1499 and cross-sums up to 2997 are constrained. -/
theorem no_genuine_grid (A B : Set ℕ) (r s : ℕ)
    (hr : r < 97) (hs : s < 97)
    (ha0 : 0 ∈ A)
    (ha_even : ∀ a ∈ A, a ≤ 1499 → a%2 = 0)
    (hb_odd : ∀ b ∈ B, b ≤ 1499 → b%2 = 1)
    (ha_hole : ∀ a ∈ A, a ≤ 1498 → a%97 ≠ r)
    (hb_hole : ∀ b ∈ B, b ≤ 1499 → b%97 ≠ s)
    (hmod3 : ∀ a ∈ A, ∀ b ∈ B, a ≤ 1498 → b ≤ 1499 → (a+b)%3 ≠ 0)
    (hprime : ∀ a ∈ A, ∀ b ∈ B, a ≤ 1498 → b ≤ 1499 → 97 ≤ a+b → (a+b).Prime)
    (hcover : ∀ p ∈ targets, p ∈ (A+B : Set ℕ)) : False := by
  have hv := genuine_grid_valid A B r s hr hs ha0 ha_even hb_odd ha_hole hb_hole
    hmod3 hprime hcover
  exact finiteCNF_unsat (valuation A B r s) ⟨hv⟩

#print axioms genuine_grid_valid
#print axioms no_genuine_grid
end Ostmann97
