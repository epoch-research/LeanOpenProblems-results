import Submission.StarDefs

/-!
# Counting ordered bipartite matchings

A greedy extension loses at most two fibers per previously chosen edge. For a
restriction along an embedding of labels, fixing all complementary coordinates
leaves at most one extension. Both counts use only the finite edge set `R`.
-/

namespace Erdos713.StarAtom

open Finset Function
open scoped Classical

variable {X Y : Type*} {R : Finset (X × Y)}

@[simp] theorem card_matchings_zero (R : Finset (X × Y)) : (matchings R 0).card = 1 := by
  have hu : matchings R 0 = univ := eq_univ_of_forall fun _ => by simp [Injective]
  simp [hu]

/-- Relabeling by an embedding preserves a matching. -/
theorem comp_mem_matchings {n k : ℕ} {w : Fin n → X × Y} (hw : w ∈ matchings R n)
    (σ : Fin k ↪ Fin n) : w ∘ σ ∈ matchings R k := by
  obtain ⟨hR, hx, hy⟩ := mem_matches.mp hw
  exact mem_matches.mpr ⟨fun i => hR (σ i), hx.comp σ.injective, hy.comp σ.injective⟩

/-- Edges sharing at least one of the two endpoints of `e`. -/
private noncomputable def touching (R : Finset (X × Y)) (e : X × Y) : Finset (X × Y) :=
  ({e.1} ×ˢ leftFiber R e.1) ∪ (rightFiber R e.2 ×ˢ {e.2})

private lemma mem_touching {e f : X × Y} (hf : f ∈ R) :
    f ∈ touching R e ↔ f.1 = e.1 ∨ f.2 = e.2 := by
  rcases e with ⟨a, b⟩
  rcases f with ⟨x, y⟩
  simp only [touching, mem_union, mem_product, mem_singleton, mem_leftFiber, mem_rightFiber]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [Or.inl h, Or.inr h]
  · rintro (rfl | rfl)
    exacts [Or.inl ⟨rfl, hf⟩, Or.inr ⟨hf, rfl⟩]

private noncomputable def available (R : Finset (X × Y)) {k : ℕ} (w : Fin k → X × Y) :=
  R \ univ.biUnion (fun i => touching R (w i))

private lemma mem_available {k : ℕ} {w : Fin k → X × Y} {e : X × Y} :
    e ∈ available R w ↔ e ∈ R ∧ e.1 ∉ Set.range (Prod.fst ∘ w) ∧
      e.2 ∉ Set.range (Prod.snd ∘ w) := by
  simp only [available, mem_sdiff, mem_biUnion, mem_univ, true_and]
  apply and_congr_right
  intro he
  simp [mem_touching he, Set.mem_range, Function.comp_def, eq_comm, forall_and]

private lemma card_available_ge {k D : ℕ} (w : Fin k → X × Y)
    (hL : ∀ x, (leftFiber R x).card ≤ D) (hR : ∀ y, (rightFiber R y).card ≤ D) :
    R.card - 2 * k * D ≤ (available R w).card := by
  have ht (i : Fin k) : (touching R (w i)).card ≤ D + D :=
    (card_union_le _ _).trans (by simpa using add_le_add (hL (w i).1) (hR (w i).2))
  have hu : (univ.biUnion fun i => touching R (w i)).card ≤ 2 * k * D := calc
    _ ≤ univ.card * (D + D) := card_biUnion_le_card_mul _ _ _ fun i _ => ht i
    _ = _ := by simp; ring
  exact (Nat.sub_le_sub_left hu R.card).trans (le_card_sdiff _ _)

private lemma cons_mem_matchings {k : ℕ} {w : Fin k → X × Y} {e : X × Y}
    (hw : w ∈ matchings R k) (he : e ∈ available R w) :
    Fin.cons e w ∈ matchings R (k + 1) := by
  obtain ⟨hm, hx, hy⟩ := mem_matches.mp hw
  obtain ⟨hR, hf, hs⟩ := mem_available.mp he
  refine mem_matches.mpr ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hR
    | succ j => simpa using hm j
  · change Injective (Prod.fst ∘ Fin.cons e w)
    rw [Fin.comp_cons]
    exact Fin.cons_injective_of_injective hf hx
  · change Injective (Prod.snd ∘ Fin.cons e w)
    rw [Fin.comp_cons]
    exact Fin.cons_injective_of_injective hs hy

/-- The greedy step: each ordered `k`-matching has at least `|R| − 2kD`
distinct choices for a new first edge. -/
theorem card_matchings_succ_ge (k : ℕ) {D : ℕ}
    (hL : ∀ x, (leftFiber R x).card ≤ D) (hR : ∀ y, (rightFiber R y).card ≤ D) :
    (matchings R k).card * (R.card - 2 * k * D) ≤ (matchings R (k + 1)).card := by
  calc
    _ = ∑ _w ∈ matchings R k, (R.card - 2 * k * D) := by simp
    _ ≤ ∑ w ∈ matchings R k, (available R w).card :=
      sum_le_sum fun w _ => card_available_ge w hL hR
    _ = ((matchings R k).sigma (available R)).card := (card_sigma _ _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn
        (fun p : Σ _w : Fin k → X × Y, X × Y => Fin.cons (α := fun _ => X × Y) p.2 p.1)
      · intro p hp
        exact cons_mem_matchings (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
      · rintro ⟨w, e⟩ _ ⟨v, f⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
        rfl

/-- Uniform power lower bound on the number of ordered matchings (natural subtraction). -/
theorem sub_pow_le_card_matchings (k : ℕ) {D : ℕ}
    (hL : ∀ x, (leftFiber R x).card ≤ D) (hR : ∀ y, (rightFiber R y).card ≤ D) :
    (R.card - 2 * k * D) ^ k ≤ (matchings R k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : R.card - 2 * (k + 1) * D ≤ R.card - 2 * k * D := by
      apply Nat.sub_le_sub_left
      gcongr
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul ((Nat.pow_le_pow_left hsub _).trans ih) hsub).trans
      (card_matchings_succ_ge k hL hR)

/-- A denominator-free version of the Bernoulli estimate: charge a lost
word of length `n+1` to one of its coordinates in the `d`-part. -/
private lemma pow_succ_le_add_loss (a d n : ℕ) :
    (a + d) ^ (n + 1) ≤ a ^ (n + 1) + (n + 1) * d * (a + d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (a + d) ^ (n + 1) * (a + d) := pow_succ _ _
      _ ≤ (a ^ (n + 1) + (n + 1) * d * (a + d) ^ n) * (a + d) := Nat.mul_le_mul_right _ ih
      _ = a ^ (n + 2) + d * a ^ (n + 1) + (n + 1) * d * (a + d) ^ (n + 1) := by ring
      _ ≤ a ^ (n + 2) + d * (a + d) ^ (n + 1) + (n + 1) * d * (a + d) ^ (n + 1) := by
        gcongr
        omega
      _ = _ := by ring

private lemma pow_le_twice_sub_pow {h d k : ℕ} (hs : 2 * k * d ≤ h) :
    h ^ k ≤ 2 * (h - d) ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    have hd : d ≤ h := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (n + 1))).trans hs
    have loss := pow_succ_le_add_loss (h - d) d n
    rw [Nat.sub_add_cancel hd] at loss
    have budget : 2 * ((n + 1) * d * h ^ n) ≤ h ^ (n + 1) := calc
      _ = (2 * (n + 1) * d) * h ^ n := by ring
      _ ≤ h * h ^ n := Nat.mul_le_mul_right _ hs
      _ = _ := (pow_succ' _ _).symm
    omega

/-- At least half of all ordered edge tuples are matchings when `4 k² D ≤ |R|`. -/
theorem pow_le_twice_card_matchings (k : ℕ) {D : ℕ}
    (hL : ∀ x, (leftFiber R x).card ≤ D) (hR : ∀ y, (rightFiber R y).card ≤ D)
    (hlarge : 4 * k ^ 2 * D ≤ R.card) : R.card ^ k ≤ 2 * (matchings R k).card := by
  apply le_trans (pow_le_twice_sub_pow (d := 2 * k * D) ?_)
    (Nat.mul_le_mul_left 2 (sub_pow_le_card_matchings k hL hR))
  calc 2 * k * (2 * k * D) = 4 * k ^ 2 * D := by ring
       _ ≤ R.card := hlarge

/-- A match with restricted tuple in `Bad` is determined by that tuple and
its `n-k` complementary edges. The elements of `Bad` need not be matches. -/
theorem card_restricted_matchings_le (R : Finset (X × Y)) {k n : ℕ}
    (σ : Fin k ↪ Fin n) (Bad : Finset (Fin k → X × Y)) :
    ((matchings R n).filter fun w => w ∘ σ ∈ Bad).card ≤ Bad.card * R.card ^ (n - k) := by
  let C : Finset (Fin n) := (univ.map σ)ᶜ
  let T := Fintype.piFinset fun _ : C => R
  calc
    _ ≤ (Bad ×ˢ T).card := by
      apply card_le_card_of_injOn (fun w : Fin n → X × Y => (w ∘ σ, fun i : C => w i))
      · intro w hw
        obtain ⟨hm, hb⟩ := mem_filter.mp hw
        exact mem_product.mpr ⟨hb, Fintype.mem_piFinset.mpr fun i => (mem_matches.mp hm).1 i⟩
      · intro u _ v _ he
        funext i
        by_cases hi : i ∈ univ.map σ
        · obtain ⟨j, -, rfl⟩ := mem_map.mp hi
          exact congrFun (congrArg Prod.fst he) j
        · exact congrFun (congrArg Prod.snd he) ⟨i, mem_compl.mpr hi⟩
    _ = _ := by simp [T, C, card_compl]

/-- In particular, a bad family on any four of the eight labels excludes
at most `Bad.card * R.card ^ 4` ordered eight-matchings. -/
theorem card_bad_extensions_le (R : Finset (X × Y)) (σ : Fin 4 ↪ Fin 8)
    (Bad : Finset (Fin 4 → X × Y)) :
    ((matchings R 8).filter fun w => w ∘ σ ∈ Bad).card ≤ Bad.card * R.card ^ 4 :=
  card_restricted_matchings_le R σ Bad

/-- Union bound for a finite family of restriction tests. No independence or
disjointness is required of the embeddings or the bad families. -/
theorem exists_matching_avoiding_of_lt {ι : Type*} [Fintype ι] (R : Finset (X × Y)) {k n : ℕ}
    (σ : ι → (Fin k ↪ Fin n)) (Bad : ι → Finset (Fin k → X × Y))
    (hbudget : (∑ j, (Bad j).card) * R.card ^ (n - k) < (matchings R n).card) :
    ∃ w ∈ matchings R n, ∀ j, w ∘ σ j ∉ Bad j := by
  let E (j : ι) := (matchings R n).filter fun w => w ∘ σ j ∈ Bad j
  have hu : (univ.biUnion E).card ≤ (∑ j, (Bad j).card) * R.card ^ (n - k) := calc
    _ ≤ ∑ j, (E j).card := card_biUnion_le
    _ ≤ ∑ j, (Bad j).card * R.card ^ (n - k) :=
      sum_le_sum fun j _ => card_restricted_matchings_le R (σ j) (Bad j)
    _ = _ := (sum_mul ..).symm
  obtain ⟨w, hm, hw⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt hbudget)
  exact ⟨w, hm, fun j hj => hw (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hm, hj⟩⟩)⟩

/-- Explicit seven-test criterion. With `h = |R| > 0`, it suffices that
`h ≥ 256D` and the sum of the seven bad cardinalities is at most `h^4/4`. -/
theorem exists_matching_avoiding_seven (R : Finset (X × Y)) {D : ℕ}
    (σ : Fin 7 → (Fin 4 ↪ Fin 8)) (Bad : Fin 7 → Finset (Fin 4 → X × Y))
    (hL : ∀ x, (leftFiber R x).card ≤ D) (hR : ∀ y, (rightFiber R y).card ≤ D)
    (hpos : 0 < R.card) (hlarge : 256 * D ≤ R.card)
    (hbad : 4 * (∑ j, (Bad j).card) ≤ R.card ^ 4) :
    ∃ w ∈ matchings R 8, ∀ j, w ∘ σ j ∉ Bad j := by
  apply exists_matching_avoiding_of_lt R σ Bad
  change (∑ j, (Bad j).card) * R.card ^ 4 < (matchings R 8).card
  have lower := pow_le_twice_card_matchings 8 hL hR hlarge
  have cost : 4 * ((∑ j, (Bad j).card) * R.card ^ 4) ≤ R.card ^ 8 := calc
    _ = (4 * (∑ j, (Bad j).card)) * R.card ^ 4 := (mul_assoc ..).symm
    _ ≤ R.card ^ 4 * R.card ^ 4 := Nat.mul_le_mul_right _ hbad
    _ = _ := by ring
  have hpow := pow_pos hpos 8
  omega

end Erdos713.StarAtom
