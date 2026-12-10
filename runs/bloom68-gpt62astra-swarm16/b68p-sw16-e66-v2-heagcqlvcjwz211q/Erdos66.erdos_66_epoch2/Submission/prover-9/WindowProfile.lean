import FormalConjecturesUtil

/-!
# Compressing sparse digit tables

A fixed row of a quadratic digit kernel contains at most two candidate roots. If a
query only tests the colors/flags on those roots, record *two optional colors*, not a
table of counts indexed by the whole palette. This keeps entropy linear in the log of
the palette size. Exterior digit summaries can be combined with many such tables.
-/

namespace Erdos66.WindowProfile

open Finset MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- Two slots suffice even when two distinct roots carry the same mark. -/
abbrev Slots (C : Type*) := Option C × Option C

/-- Sum of a test over the recorded marks; empty slots contribute zero. -/
def query {C : Type*} (slots : Slots C) (f : C → ℕ) : ℕ :=
  slots.1.elim 0 f + slots.2.elim 0 f

private theorem slots_exist {A C : Type*} (s : Finset A) (mark : A → C) (hc : s.card ≤ 2) :
    ∃ slots : Slots C, ∀ f : C → ℕ, query slots f = ∑ a ∈ s, f (mark a) := by
  classical
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
  · obtain rfl := Finset.card_eq_zero.mp h
    exact ⟨(none,none), by simp [query]⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨(some (mark x),none), by simp [query]⟩
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨(some (mark x),some (mark y)), by simp [query,hxy]⟩

/-- Compress one marked row into two slots. -/
def pack {A C : Type*} (s : Finset A) (mark : A → C) (hc : s.card ≤ 2) : Slots C :=
  (slots_exist s mark hc).choose

theorem query_pack {A C : Type*} (s : Finset A) (mark : A → C) (hc : s.card ≤ 2) (f : C → ℕ) :
    query (pack s mark hc) f = ∑ a ∈ s, f (mark a) :=
  (slots_exist s mark hc).choose_spec f

open scoped Classical in
theorem filter_card_from_pack {A C : Type*} (s : Finset A) (mark : A → C) (hc : s.card ≤ 2)
    (P : C → Prop) : (s.filter (fun a ↦ P (mark a))).card =
      query (pack s mark hc) (fun c ↦ if P c then 1 else 0) := by
  rw [query_pack,Finset.card_filter]

/-- A summary comprises the exterior digits and a marked short row for each table key in
each common-window digit. Exterior data can include upper and lower seam information. -/
abbrev Summary {J : Type*} (E : Type*) (Key Color : J → Type*) :=
  E × ((j : J) → Key j → Slots (Color j))

section Encode
variable {N J E : Type*} {Key Color X : J → Type*}
variable (exterior : N → E) (row : (n : N) → (j : J) → Key j → Finset (X j))
  (mark : (n : N) → (j : J) → Key j → X j → Color j)
  (small : ∀ n j k, (row n j k).card ≤ 2)

def encode (n : N) : Summary E Key Color :=
  (exterior n, fun j k ↦ pack (row n j k) (mark n j k) (small n j k))

open scoped Classical in
/-- Collision of summaries implies identical *entire* local counting kernels, for all
mask predicates (in particular simultaneously in all choices of random masks). -/
theorem same_rows {n m : N} (he : encode exterior row mark small n = encode exterior row mark small m) :
    exterior n = exterior m ∧ ∀ j (k : Key j) (P : Color j → Prop),
      ((row n j k).filter (fun x ↦ P (mark n j k x))).card =
        ((row m j k).filter (fun x ↦ P (mark m j k x))).card := by
  refine ⟨congrArg Prod.fst he, fun j k P ↦ ?_⟩
  rw [filter_card_from_pack _ _ (small n j k), filter_card_from_pack _ _ (small m j k)]
  have hslots := congrArg (fun z : Summary E Key Color ↦ z.2 j k) he
  exact congrArg (fun slots ↦ query slots (fun c ↦ if P c then 1 else 0)) hslots
end Encode

section Count
variable {J E : Type*} {Key Color : J → Type*} [Fintype J] [Fintype E]
  [DecidableEq J] [∀ j, Fintype (Key j)] [∀ j, DecidableEq (Key j)] [∀ j, Fintype (Color j)]

/-- Total count of profiles. This is independent of the sizes of the root domains. -/
theorem card_summary : Fintype.card (Summary E Key Color) =
    Fintype.card E * ∏ j : J, (Fintype.card (Color j) + 1)^(2*Fintype.card (Key j)) := by
  simp only [Summary,Slots,Fintype.card_prod,Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_option,
    ← sq,pow_mul]

/-- An exact logarithmic entropy formula, convenient for varying moduli and palettes. -/
theorem log_card_summary [Nonempty E] : Real.log (Fintype.card (Summary E Key Color)) =
    Real.log (Fintype.card E) + ∑ j : J, (2*(Fintype.card (Key j) : ℝ)) *
      Real.log (Fintype.card (Color j) + 1 : ℝ) := by
  rw [card_summary, Nat.cast_mul, Nat.cast_prod, Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun i _ ↦ by positivity)]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [Real.log_pow]

end Count

/-- A finite net of actual targets, containing one representative for each occurring code. -/
lemma representative_net {N B : Type*} [Fintype B] (S : Finset N) (code : N → B) :
    ∃ T : Finset N, T ⊆ S ∧ T.card ≤ Fintype.card B ∧
      ∀ n ∈ S, ∃ m ∈ T, code m = code n := by
  classical
  let W := S.image code
  have hw (x : W) : ∃ n ∈ S, code n = x.val := Finset.mem_image.mp x.prop
  let rep (x : W) := (hw x).choose
  refine ⟨Finset.univ.image rep, ?_, Finset.card_image_le.trans ?_, ?_⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hw b).choose_spec.1
  · simp only [Finset.card_univ,Fintype.card_coe]
    exact Finset.card_le_univ W
  · intro n hn
    let b : W := ⟨code n,Finset.mem_image_of_mem code hn⟩
    exact ⟨rep b, Finset.mem_image_of_mem rep (Finset.mem_univ b), (hw b).choose_spec.2⟩

/-- Union bound over a sparse net. No measurability of bad events is needed for the
inequality; `μ` may also be a finite discrete probability measure. -/
lemma measure_bad_union {N B Ω : Type*} [Fintype B] [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset N) (code : N → B) (bad : N → Set Ω) (ε : ℝ≥0∞)
    (same : ∀ n ∈ S, ∀ m ∈ S, code n = code m → bad n = bad m)
    (one_bad : ∀ n ∈ S, μ (bad n) ≤ ε) :
    μ (⋃ n ∈ S, bad n) ≤ (Fintype.card B : ℝ≥0∞) * ε := by
  classical
  obtain ⟨T,hTS,hcard,hnet⟩ := representative_net S code
  have heq : (⋃ n ∈ S, bad n) = (⋃ n ∈ T, bad n) := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨n,hn,hx⟩
      obtain ⟨m,hm,hmn⟩ := hnet n hn
      exact ⟨m,hm, (same m (hTS hm) n hn hmn).symm ▸ hx⟩
    · rintro ⟨n,hn,hx⟩
      exact ⟨n,hTS hn,hx⟩
  rw [heq]
  refine (measure_biUnion_finset_le T bad).trans ?_
  calc
    ∑ n ∈ T, μ (bad n) ≤ ∑ _ ∈ T, ε := Finset.sum_le_sum fun n hn ↦ one_bad n (hTS hn)
    _ = (T.card : ℝ≥0∞) * ε := by simp
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast hcard) ε

end
end Erdos66.WindowProfile
