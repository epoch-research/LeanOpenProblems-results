import Mathlib

/-! # Labeled binary-edge masks and cycle flips

`tree_inj` proves tree-mask injectivity in the presented group, on *any* finite
two-out directed graph with a sink. Under `CycleLaw` with `0 < H`,
`score_eq_iff_reach` gives comparability by forward flips, and `ternary_drift`
and `ternary_drift_bound` give the nonzero-multiple and absolute-drift conclusions.

Cycles are minimal nonempty successor-closed finsets of nonsinks (see below).
Nonsinks `I` need not have distinct labeled successors. -/
namespace RootCycleFlow

open Function
variable {I : Type*} [Fintype I]

/-- `none` is the sink, `true` chooses the plus edge. -/
def step (u v : I → Option I) (x : I → Bool) : Option I → Option I
  | none => none
  | some i => if x i then u i else v i

def Tree (u v : I → Option I) (x : I → Bool) : Prop :=
  ∀ i : I, ∃ n : ℕ, (step u v x)^[n] (some i) = none

def bit (s : Bool) : ℤ := if s then 1 else 0

/-- Testing vanishing divergence against all potentials equal to zero at the sink. -/
def Balanced (u v : I → Option I) (a b : I → ℤ) : Prop :=
  ∀ p : Option I → ℤ, p none = 0 →
    ∑ i, (a i * (p (some i) - p (u i)) + b i * (p (some i) - p (v i))) = 0

theorem balanced_neg {u v : I → Option I} {a b : I → ℤ} (h : Balanced u v a b) :
    Balanced u v (-a) (-b) := by
  intro p hp
  simpa only [Pi.neg_apply, neg_mul, ← neg_add, Finset.sum_neg_distrib, neg_eq_zero] using h p hp

/-- Positive outgoing-flow tails form a trap for the first mask's choices. -/
theorem pos_trap {u v : I → Option I} {x y : I → Bool} {a b : I → ℤ}
    (hab : Balanced u v a b) (hbit : ∀ i, a i - b i = bit (x i) - bit (y i)) :
    ∃ p : Option I → ℤ, p none = 0 ∧ (∀ i, p (some i) = 1 ↔ 0 < a i ∨ 0 < b i) ∧
      ∀ j, p j = 1 → p (step u v x j) = 1 := by
  classical
  let p : Option I → ℤ := fun j => j.elim 0 (fun i => if 0 < a i ∨ 0 < b i then 1 else 0)
  have hs (i : I) : p (some i) = 1 ↔ 0 < a i ∨ 0 < b i := by
    by_cases h : 0 < a i ∨ 0 < b i <;> simp [p, h]
  refine ⟨p, rfl, hs, ?_⟩
  have h01 (j : Option I) : 0 ≤ p j ∧ p j ≤ 1 := by
    cases j with
    | none => norm_num [p]
    | some i => dsimp [p]; split <;> omega
  have ht (i : I) : 0 ≤ a i * (p (some i) - p (u i)) ∧ 0 ≤ b i * (p (some i) - p (v i)) := by
    by_cases h : 0 < a i ∨ 0 < b i
    · have d := hbit i
      have hn : 0 ≤ a i ∧ 0 ≤ b i := by
        cases hx : x i <;> cases hy : y i <;> simp [bit, hx, hy] at d <;> omega
      rw [(hs i).mpr h]
      exact ⟨mul_nonneg hn.1 (sub_nonneg.mpr (h01 _).2), mul_nonneg hn.2 (sub_nonneg.mpr (h01 _).2)⟩
    · have hz : p (some i) = 0 := by simp [p, h]
      rw [hz, zero_sub, zero_sub]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (by omega) (by have := (h01 (u i)).1; omega),
             mul_nonneg_of_nonpos_of_nonpos (by omega) (by have := (h01 (v i)).1; omega)⟩
  have hi (i : I) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => add_nonneg (ht j).1 (ht j).2)).mp
    (hab p rfl) i (Finset.mem_univ i)
  rintro (_ | i) hp
  · norm_num [p] at hp
  · have hpos := (hs i).mp hp
    have h := hi i
    have hh := ht i
    have d := hbit i
    cases hx : x i with
    | false =>
      have hb : 0 < b i := by cases hy : y i <;> simp [bit, hx, hy] at d <;> omega
      have hz : b i * (p (some i) - p (v i)) = 0 := by omega
      have hd := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hb)
      simp only [step, hx, Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have ha : 0 < a i := by cases hy : y i <;> simp [bit, hx, hy] at d <;> omega
      have hz : a i * (p (some i) - p (u i)) = 0 := by omega
      have hd := (mul_eq_zero.mp hz).resolve_left (ne_of_gt ha)
      simp only [step, hx, ↓reduceIte]; omega

/-- A first mask reaching the sink everywhere excludes positive flow. -/
theorem nonpos_of_tree {u v : I → Option I} {x y : I → Bool} {a b : I → ℤ}
    (hab : Balanced u v a b) (hbit : ∀ i, a i - b i = bit (x i) - bit (y i)) (ht : Tree u v x) :
    ∀ i, a i ≤ 0 ∧ b i ≤ 0 := by
  obtain ⟨p, h0, hp, hstep⟩ := pos_trap hab hbit
  intro i
  by_contra! bad
  obtain ⟨n, hn⟩ := ht i
  have h := Function.Iterate.rec (fun j => p j = 1) ((hp i).2 (by omega)) hstep n
  rw [hn, h0] at h
  contradiction

section Lattice
variable [DecidableEq I]

def e : Option I → (I → ℤ)
  | none => 0
  | some i => Pi.single i 1

def row (u v : I → Option I) (i : I) : I → ℤ := (2 : ℤ) • e (some i) - e (u i) - e (v i)

def digit (v : I → Option I) (i : I) : I → ℤ := e (some i) - e (v i)

def raw (v : I → Option I) (x : I → Bool) : I → ℤ := ∑ i, bit (x i) • digit v i

abbrev Group (u v : I → Option I) := (I → ℤ) ⧸ Submodule.span ℤ (Set.range (row u v))

def score (u v : I → Option I) (x : I → Bool) : Group u v := Submodule.Quotient.mk (raw v x)

/-- The coefficient of the plus edge is exactly the Laplacian-row lift. -/
theorem lift_score {u v : I → Option I} {x y : I → Bool} (h : score u v x = score u v y) :
    ∃ z : I → ℤ, Balanced u v z (fun i => z i - (bit (x i) - bit (y i))) := by
  have hm := (Submodule.Quotient.eq _).mp h
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨z, ?_⟩
  intro p h0
  let eval := Fintype.linearCombination ℤ (fun i : I => p (some i))
  have he (t : Option I) : eval (e t) = p t := by cases t <;> simp [eval, e, h0]
  have hh := congrArg (fun a => eval a) hz
  change eval (∑ i, z i • row u v i) = eval (raw v x - raw v y) at hh
  simp only [row, raw, digit, map_sum, map_sub, LinearMap.map_smul, he] at hh
  simp only [zsmul_eq_mul, Int.cast_id] at hh
  calc
    _ = (∑ i, z i * (2 * p (some i) - p (u i) - p (v i))) -
        ((∑ i, bit (x i) * (p (some i) - p (v i))) - (∑ i, bit (y i) * (p (some i) - p (v i)))) := by
          simp only [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 0 := sub_eq_zero.mpr hh

/-- Labeled tree masks are injective in the exact presented group from the question. -/
theorem tree_inj {u v : I → Option I} {x y : I → Bool}
    (hx : Tree u v x) (hy : Tree u v y) (h : score u v x = score u v y) : x = y := by
  obtain ⟨a, ha⟩ := lift_score h
  let b := fun i => a i - (bit (x i) - bit (y i))
  change Balanced u v a b at ha
  have hd (i) : a i - b i = bit (x i) - bit (y i) := by dsimp [b]; ring
  have hd' (i) : (-a) i - (-b) i = bit (y i) - bit (x i) := by simp; linarith [hd i]
  have n₁ := nonpos_of_tree ha hd hx
  have n₂ := nonpos_of_tree (balanced_neg ha) hd' hy
  funext i
  have d := hd i
  have h₁ := n₁ i
  have h₂ := n₂ i
  simp only [Pi.neg_apply] at h₂
  have hbit : bit (x i) = bit (y i) := by omega
  cases hxi : x i <;> cases hyi : y i <;> simp [bit, hxi, hyi] at hbit ⊢

end Lattice
/-!
A simple cycle for a deterministic successor can be stored just by its vertex
set: it is a minimal nonempty forward-closed set not containing the sink.
Following a successor within any such set yields a cyclic orbit by finiteness;
minimality gives the whole set. Conversely a single cyclic orbit is minimal.
-/
def Closed (u v : I → Option I) (x : I → Bool) (C : Finset I) : Prop :=
  ∀ i ∈ C, ∃ j ∈ C, step u v x (some i) = some j

def SimpleCycle (u v : I → Option I) (x : I → Bool) (C : Finset I) : Prop :=
  Minimal (fun S => S.Nonempty ∧ Closed u v x S) C

def sign (s : Bool) : ℤ := if s then 1 else -1

def CycleLaw (u v : I → Option I) (r : I) (H : ℤ) : Prop :=
  ∀ x C, SimpleCycle u v x C → r ∈ C ∧ ∑ i ∈ C, sign (x i) = H

def mass (x : I → Bool) : ℤ := ∑ i, bit (x i)

theorem mass_nonneg (x : I → Bool) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun i _ => by cases h : x i <;> simp [bit])

variable [DecidableEq I]

def toggle (x : I → Bool) (C : Finset I) : I → Bool := fun i => if i ∈ C then !(x i) else x i

def Move (u v : I → Option I) (x y : I → Bool) : Prop :=
  ∃ C, SimpleCycle u v x C ∧ y = toggle x C

abbrev Reach (u v : I → Option I) := Relation.ReflTransGen (Move u v)

omit [DecidableEq I] in
theorem cycle_of_not_tree {u v : I → Option I} {x : I → Bool} (h : ¬ Tree u v x) :
    ∃ C, SimpleCycle u v x C := by
  classical
  let S := Finset.univ.filter (fun i : I => ∀ n : ℕ, (step u v x)^[n] (some i) ≠ none)
  have hS (i : I) : i ∈ S ↔ ∀ n : ℕ, (step u v x)^[n] (some i) ≠ none := by simp [S]
  have hne : S.Nonempty := by
    simp only [Tree, not_forall, not_exists] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (hS i).2 hi⟩
  have hc : Closed u v x S := by
    intro i hi
    cases he : step u v x (some i) with
    | none => exact False.elim (((hS i).1 hi 1) (by simpa using he))
    | some j =>
      refine ⟨j, (hS j).2 (fun n hn => ((hS i).1 hi (n+1)) ?_), rfl⟩
      rwa [Function.iterate_succ_apply, he]
  obtain ⟨C, _, hC⟩ := exists_minimal_le_of_wellFoundedLT (fun D : Finset I => D.Nonempty ∧ Closed u v x D) S ⟨hne, hc⟩
  exact ⟨C, hC⟩

omit [Fintype I] [DecidableEq I] in
theorem not_tree_of_cycle {u v : I → Option I} {x : I → Bool} {C : Finset I}
    (h : SimpleCycle u v x C) : ¬ Tree u v x := by
  let P : Option I → Prop := fun j => ∃ i ∈ C, j = some i
  have hs : ∀ j, P j → P (step u v x j) := by
    rintro _ ⟨i, hi, rfl⟩; exact h.prop.2 i hi
  intro ht
  obtain ⟨i, hi⟩ := h.prop.1
  obtain ⟨n, hn⟩ := ht i
  have hp := Function.Iterate.rec P (show P (some i) from ⟨i, hi, rfl⟩) hs n
  rw [hn] at hp
  simp [P] at hp

omit [Fintype I] in
theorem cycle_sum {u v : I → Option I} {x : I → Bool} {C : Finset I} (h : SimpleCycle u v x C)
    {A : Type*} [AddCommMonoid A] (p : Option I → A) :
    ∑ i ∈ C, p (step u v x (some i)) = ∑ i ∈ C, p (some i) := by
  let g := fun i => (step u v x (some i)).getD i
  have hg (i) (hi : i ∈ C) : g i ∈ C ∧ step u v x (some i) = some (g i) := by
    obtain ⟨j, hj, he⟩ := h.prop.2 i hi
    simpa [g, he] using hj
  have hsub : C.image g ⊆ C := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact (hg _ hi).1
  have eq : C.image g = C := h.eq_of_le ⟨h.prop.1.image g, fun j hj =>
    ⟨g j, Finset.mem_image_of_mem _ (hsub hj), (hg j (hsub hj)).2⟩⟩ hsub
  calc
    _ = ∑ i ∈ C, p (some (g i)) := Finset.sum_congr rfl (fun i hi => congrArg p (hg i hi).2)
    _ = ∑ j ∈ C.image g, p (some j) := (Finset.sum_image (f := fun j => p (some j)) (Finset.card_image_iff.mp (congrArg Finset.card eq))).symm
    _ = _ := by rw [eq]

theorem flip_lift {u v : I → Option I} {x : I → Bool} {C : Finset I} (h : SimpleCycle u v x C) :
    raw v x - raw v (toggle x C) = ∑ i ∈ C, (if x i then row u v i else 0) := by
  have htel : ∑ i ∈ C, (e (step u v x (some i)) - e (some i)) = 0 := by
    rw [Finset.sum_sub_distrib, cycle_sum h e, sub_self]
  calc
    _ = ∑ i ∈ C, (e (step u v x (some i)) - e (some i) + (if x i then row u v i else 0)) := by
      rw [raw, raw, ← Finset.sum_sub_distrib, ← Finset.sum_ite_mem_eq C]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C <;> cases hx : x i <;> simp [digit, row, toggle, step, bit, hx, hi, two_smul]
      abel
    _ = _ := by rw [Finset.sum_add_distrib, htel, zero_add]

theorem move_score {u v : I → Option I} {x y : I → Bool} (h : Move u v x y) : score u v x = score u v y := by
  obtain ⟨C, hC, rfl⟩ := h
  apply (Submodule.Quotient.eq _).2
  rw [flip_lift hC]
  exact Submodule.sum_mem _ (fun i _ => by split <;> first | exact Submodule.subset_span (Set.mem_range_self _) | exact Submodule.zero_mem _)

theorem flip_mass (x : I → Bool) (C : Finset I) : mass x - mass (toggle x C) = ∑ i ∈ C, sign (x i) := by
  rw [mass, mass, ← Finset.sum_sub_distrib, ← Finset.sum_ite_mem_eq C]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ C <;> cases hx : x i <;> simp [sign, bit, toggle, hi, hx]

theorem move_mass {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) {x y : I → Bool}
    (m : Move u v x y) : mass x - mass y = H := by
  obtain ⟨C, hC, rfl⟩ := m
  exact (flip_mass x C).trans (h _ _ hC).2

omit [Fintype I] in
/-- The unique selected cycle (if it exists) contains the common root. -/
theorem cycle_unique {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) {x : I → Bool}
    {C D : Finset I} (hC : SimpleCycle u v x C) (hD : SimpleCycle u v x D) : C = D := by
  have hne : (C ∩ D).Nonempty := ⟨r, Finset.mem_inter.mpr ⟨(h _ _ hC).1, (h _ _ hD).1⟩⟩
  have hc : Closed u v x (C ∩ D) := by
    intro i hi
    obtain ⟨j, hj, he⟩ := hC.prop.2 i (Finset.mem_inter.mp hi).1
    obtain ⟨k, hk, hf⟩ := hD.prop.2 i (Finset.mem_inter.mp hi).2
    obtain rfl := Option.some.inj (he.symm.trans hf)
    exact ⟨_, Finset.mem_inter.mpr ⟨hj, hk⟩, he⟩
  exact (hC.eq_of_le ⟨hne, hc⟩ Finset.inter_subset_left).symm.trans (hD.eq_of_le ⟨hne, hc⟩ Finset.inter_subset_right)

omit [Fintype I] [DecidableEq I] in
theorem cycle_congr_on {u v : I → Option I} {x y : I → Bool} {C : Finset I}
    (h : SimpleCycle u v x C) (he : ∀ i ∈ C, x i = y i) : SimpleCycle u v y C := by
  have hc (D : Finset I) (hd : D ⊆ C) : Closed u v x D ↔ Closed u v y D := by
    constructor <;> intro H i hi <;> simpa only [step, he i (hd hi)] using H i hi
  exact ⟨⟨h.prop.1, (hc _ le_rfl).mp h.prop.2⟩, fun D hD hDC => h.le_of_le ⟨hD.1, (hc _ hDC).mpr hD.2⟩ hDC⟩

omit [Fintype I] in
theorem move_unique_right {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H)
    {x y z : I → Bool} (m : Move u v x y) (n : Move u v x z) : y = z := by
  obtain ⟨C, hC, rfl⟩ := m; obtain ⟨D, hD, rfl⟩ := n
  rw [cycle_unique h hC hD]

omit [Fintype I] in
theorem move_unique_left {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H)
    {x y z : I → Bool} (m : Move u v x z) (n : Move u v y z) : x = y := by
  obtain ⟨C, hC, hz⟩ := m; obtain ⟨D, hD, hz'⟩ := n
  have h₁ (i) (hi : i ∈ C) : x i = !(z i) := by simp [hz, toggle, hi]
  have h₂ (i) (hi : i ∈ D) : y i = !(z i) := by simp [hz', toggle, hi]
  have eq := cycle_unique h (cycle_congr_on (y := fun i => !(z i)) hC h₁) (cycle_congr_on hD h₂)
  subst D
  funext i
  by_cases hi : i ∈ C
  · exact (h₁ i hi).trans (h₂ i hi).symm
  · simpa [toggle, hi] using congrFun (hz.symm.trans hz') i

theorem exists_tree_path {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) (hH : 0 < H)
    (x : I → Bool) : ∃ t, Reach u v x t ∧ Tree u v t := by
  classical
  induction x using (measure fun x : I → Bool => (mass x).toNat).wf.induction with
  | h x ih =>
    by_cases ht : Tree u v x
    · exact ⟨x, .refl, ht⟩
    obtain ⟨C, hC⟩ := cycle_of_not_tree ht
    have m : Move u v x (toggle x C) := ⟨C, hC, rfl⟩
    have lt : (mass (toggle x C)).toNat < (mass x).toNat := by
      have hd := move_mass h m
      have hn := mass_nonneg (toggle x C)
      omega
    obtain ⟨t, hp, hT⟩ := ih _ lt
    exact ⟨t, .head m hp, hT⟩

theorem reach_score {u v : I → Option I} {x y : I → Bool} (h : Reach u v x y) : score u v x = score u v y := by
  induction h with
  | refl => rfl
  | tail _ m ih => exact ih.trans (move_score m)

/-- In a relation with unique predecessors, two chains ending at the same point are comparable. -/
theorem comparable {A : Type*} {R : A → A → Prop}
    (uniq : ∀ {a b t}, R a t → R b t → a = b) {a b t}
    (p : Relation.ReflTransGen R a t) (q : Relation.ReflTransGen R b t) :
    Relation.ReflTransGen R a b ∨ Relation.ReflTransGen R b a := by
  induction p with
  | refl => exact .inr q
  | tail p m ih =>
    obtain e | ⟨s, q', n⟩ := q.cases_tail
    · exact .inl (e ▸ p.tail m)
    · exact ih (uniq n m ▸ q')

theorem score_eq_iff_reach {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) (hH : 0 < H)
    {x y : I → Bool} : score u v x = score u v y ↔ Reach u v x y ∨ Reach u v y x := by
  refine ⟨fun he => ?_, fun hp => hp.elim reach_score (fun p => (reach_score p).symm)⟩
  obtain ⟨t, hx, ht⟩ := exists_tree_path h hH x
  obtain ⟨s, hy, hs⟩ := exists_tree_path h hH y
  have eq := tree_inj ht hs ((reach_score hx).symm.trans (he.trans (reach_score hy)))
  exact comparable (R := Move u v) (t := s) (fun m n => move_unique_left h m n) (eq ▸ hx) hy

theorem reach_count {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H)
    {x y : I → Bool} (p : Reach u v x y) : ∃ n : ℕ, mass x - mass y = n * H ∧ (n = 0 → x = y) := by
  induction p with
  | refl => exact ⟨0, by simp, by simp⟩
  | tail _ m ih =>
    obtain ⟨n, hn, _⟩ := ih
    refine ⟨n+1, ?_, by simp⟩
    push_cast
    rw [add_mul, one_mul]
    linarith [move_mass h m]

theorem mask_drift {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) (hH : 0 < H)
    {x y : I → Bool} (hxy : x ≠ y) (he : score u v x = score u v y) :
    ∃ k : ℤ, k ≠ 0 ∧ mass x - mass y = k * H := by
  obtain p | p := (score_eq_iff_reach h hH).mp he <;> obtain ⟨n, hn, hz⟩ := reach_count h p
  · exact ⟨n, by exact_mod_cast fun z => hxy (hz z), hn⟩
  · refine ⟨-(n : ℤ), neg_ne_zero.mpr (by exact_mod_cast fun z => hxy (hz z).symm), ?_⟩
    rw [neg_mul, ← hn]; abel

/-- Every nonzero ternary kernel vector has nonzero drift in `H ℤ`. -/
theorem ternary_drift {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) (hH : 0 < H)
    {w : I → ℤ} (ht : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) (hnz : w ≠ 0)
    (hk : Submodule.Quotient.mk (∑ i, w i • digit v i) = (0 : Group u v)) :
    ∃ k : ℤ, k ≠ 0 ∧ ∑ i, w i = k * H := by
  let x := fun i => decide (w i = 1)
  let y := fun i => decide (w i = -1)
  have hd (i) : bit (x i) - bit (y i) = w i := by
    obtain hw | hw | hw := ht i <;> simp [x, y, bit, hw]
  have hr : raw v x - raw v y = ∑ i, w i • digit v i := by
    simp only [raw, ← Finset.sum_sub_distrib, ← sub_smul, hd]
  have he : score u v x = score u v y := by
    apply (Submodule.Quotient.eq _).2
    rwa [hr, ← Submodule.Quotient.mk_eq_zero]
  have hxy : x ≠ y := by
    intro e
    apply hnz; funext i; simpa [e] using (hd i).symm
  have hw : mass x - mass y = ∑ i, w i := by simp [mass, ← Finset.sum_sub_distrib, hd]
  simpa only [hw] using mask_drift h hH hxy he

theorem ternary_drift_bound {u v : I → Option I} {r : I} {H : ℤ} (h : CycleLaw u v r H) (hH : 0 < H)
    {w : I → ℤ} (ht : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) (hnz : w ≠ 0)
    (hk : Submodule.Quotient.mk (∑ i, w i • digit v i) = (0 : Group u v)) :
    H ≤ |∑ i, w i| := by
  obtain ⟨k, hne, hd⟩ := ternary_drift h hH ht hnz hk
  rw [hd, abs_mul, abs_of_pos hH]
  have hk' : 1 ≤ |k| := by have := abs_pos.mpr hne; omega
  simpa using mul_le_mul_of_nonneg_right hk' hH.le

end RootCycleFlow
