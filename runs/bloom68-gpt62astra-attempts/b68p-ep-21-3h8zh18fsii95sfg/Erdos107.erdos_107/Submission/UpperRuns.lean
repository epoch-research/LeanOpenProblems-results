import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Order

/-!
# Ordered edge runs and the Pascal recurrence

A run travels monotonically in one direction, using strictly increasing edge weights.
The binomial extraction uses **no** interpolation property of the weights. Interpolation
is only used afterwards to certify the signs of *all* triples of a run, not just those
formed by adjacent edges.
-/

namespace Erdos107.Upper

variable {α : Type*}

/-- A predicate on triples in increasing order of the projection `x`. -/
def Triples (x : α → ℝ) (s : Finset α) (P : α → α → α → Prop) : Prop :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → ∀ ⦃k⦄, k ∈ s → x i < x j → x j < x k → P i j k

lemma Triples.mono {x : α → ℝ} {s t : Finset α} {P : α → α → α → Prop}
    (h : Triples x s P) (ht : t ⊆ s) : Triples x t P :=
  fun _ hi _ hj _ hk => h (ht hi) (ht hj) (ht hk)

/-- A run of `k+2` vertices in `s`, ordered by `x`, with final edge `(i,j)`. -/
inductive Run (x : α → ℝ) (w : α → α → ℝ) (s : Finset α) : ℕ → α → α → Prop
  | pair {i j} : i ∈ s → j ∈ s → x i < x j → Run x w s 0 i j
  | snoc {k i j l} : Run x w s k i j → l ∈ s → x j < x l → w i j < w j l →
      Run x w s (k+1) j l

variable {x : α → ℝ} {w : α → α → ℝ} {s t : Finset α} {k : ℕ} {i j : α}

lemma Run.edge (h : Run x w s k i j) : i ∈ s ∧ j ∈ s ∧ x i < x j := by
  induction h with
  | pair ha hb hab => exact ⟨ha, hb, hab⟩
  | snoc _ hc hbc _ ih => exact ⟨ih.2.1, hc, hbc⟩

lemma Run.mono (h : Run x w s k i j) (hst : s ⊆ t) : Run x w t k i j := by
  induction h with
  | pair ha hb hab => exact .pair (hst ha) (hst hb) hab
  | snoc _ hc hbc hw ih => exact .snoc ih (hst hc) hbc hw

private lemma ordered_pair (hx : Set.InjOn x s) (hs : 1 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, x i < x j := by
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hs
  rcases lt_or_gt_of_ne (fun e => hne (hx hi hj e) : x i ≠ x j) with h | h
  · exact ⟨i, hi, j, hj, h⟩
  · exact ⟨j, hj, i, hi, h⟩

/-- Cups–caps extraction for arbitrary ordered edge data. The reverse run reads an edge's
weight in the original left-to-right order as well. The only condition on weights is
that the two incident weights of an ordered triple are unequal. -/
theorem binomial_runs (x : α → ℝ) (w : α → α → ℝ) (a b : ℕ) :
    ∀ (s : Finset α), Set.InjOn x s → Triples x s (fun i j k => w i j ≠ w j k) →
    (a+b).choose a < s.card →
    (∃ i j, Run (-x) (Function.swap w) s a i j) ∨ (∃ i j, Run x w s b i j) := by
  classical
  induction a, b using Nat.pincerRecursion with
  | Ha0 a =>
    intro s hx _ hs
    obtain ⟨i, hi, j, hj, hij⟩ := ordered_pair hx (by simpa using hs)
    exact Or.inr ⟨i, j, .pair hi hj hij⟩
  | H0b b =>
    intro s hx _ hs
    obtain ⟨i, hi, j, hj, hij⟩ := ordered_pair hx (by simpa using hs)
    exact Or.inl ⟨j, i, .pair hj hi (neg_lt_neg hij)⟩
  | H a b ih₁ ih₂ =>
    intro s hx hne hs
    -- Start points of caps of length `a + 2`, i.e. final vertices of reverse runs.
    let t := s.filter (fun p => ∃ v, Run (-x) (Function.swap w) s a v p)
    have hts : t ⊆ s := Finset.filter_subset _ _
    have hds : s \ t ⊆ s := Finset.sdiff_subset
    have count := Finset.card_sdiff_add_card_eq_card hts
    have pascal : (a+1+(b+1)).choose (a+1) =
        (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
      rw [show a+1+(b+1) = a+(b+1)+1 by omega, show a+1+b = a+(b+1) by omega]
      exact Nat.choose_succ_succ _ _
    rw [pascal] at hs
    by_cases hd : (a+(b+1)).choose a < (s \ t).card
    · rcases ih₁ _ (hx.mono (Finset.coe_subset.mpr hds)) (hne.mono hds) hd with
        ⟨i, p, h⟩ | ⟨i, p, h⟩
      · obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp h.edge.2.1
        exact (hn (Finset.mem_filter.mpr ⟨hp, i, h.mono hds⟩)).elim
      · exact Or.inr ⟨i, p, h.mono hds⟩
    · have ht : (a+1+b).choose (a+1) < t.card := by omega
      rcases ih₂ _ (hx.mono (Finset.coe_subset.mpr hts)) (hne.mono hts) ht with
        ⟨v, p, h⟩ | ⟨u, p, h⟩
      · exact Or.inl ⟨v, p, h.mono hts⟩
      · -- The two runs meet at `p`. Comparing their last weights extends one of them.
        obtain ⟨hp, v, g⟩ := Finset.mem_filter.mp h.edge.2.1
        have h' := h.mono hts
        have hpv : x p < x v := neg_lt_neg_iff.mp g.edge.2.2
        rcases lt_or_gt_of_ne (hne h'.edge.1 hp g.edge.1 h'.edge.2.2 hpv) with up | down
        · exact Or.inr ⟨p, v, h'.snoc g.edge.1 hpv up⟩
        · exact Or.inl ⟨p, u, g.snoc h'.edge.1 (neg_lt_neg h'.edge.2.2) down⟩

/-- Secant interpolation in an ordered chart: an outside edge has weight strictly
between the weights of the two incident edges when they are increasing. -/
def Interpolates (x : α → ℝ) (w : α → α → ℝ) : Prop :=
  ∀ ⦃a b c⦄, x a < x b → x b < x c → w a b < w b c → w a b < w a c ∧ w a c < w b c

/-- The auxiliary invariant bounds *all* weights into the last vertex by the weight
of the last edge. This is what allows the next local comparison to control all triples. -/
private theorem Run.realize_aux (h : Run x w s k i j) (hw : Interpolates x w) :
    ∃ t ⊆ s, t.card = k+2 ∧ Triples x t (fun u v z => w u v < w v z) ∧ j ∈ t ∧
      ∀ p ∈ t, p = j ∨ (x p < x j ∧ w p j ≤ w i j) := by
  classical
  induction h with
  | @pair i j hi hj hij =>
    have hne : i ≠ j := fun e => hij.ne (congrArg x e)
    refine ⟨{i,j}, Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),
      Finset.card_pair hne, ?_, by simp, ?_⟩
    · intro u hu v hv z hz huv hvz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hz
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hz with rfl | rfl <;> order
    · simp [hij]
  | @snoc k i j z run hz hjz hijz ih =>
    obtain ⟨t, hts, hcard, ht, hj, last⟩ := ih
    have below (p) (hp : p ∈ t) : x p < x z := by
      rcases last p hp with rfl | h
      · exact hjz
      · exact h.1.trans hjz
    have below' (p) (hp : p ∈ insert z t) : x p ≤ x z := by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact le_rfl
      · exact (below p h).le
    have hzt : z ∉ t := fun h => (below z h).false
    refine ⟨insert z t, Finset.insert_subset hz hts, by rw [Finset.card_insert_of_notMem hzt, hcard],
      ?_, Finset.mem_insert_self _ _, ?_⟩
    · intro u hu v hv q hq huv hvq
      have hu' : u ∈ t := (Finset.mem_insert.mp hu).resolve_left fun e =>
        (huv.trans_le (below' v hv)).ne (congrArg x e)
      have hv' : v ∈ t := (Finset.mem_insert.mp hv).resolve_left fun e =>
        (hvq.trans_le (below' q hq)).ne (congrArg x e)
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rcases last v hv' with rfl | ⟨hvj, hweight⟩
        · rcases last u hu' with rfl | h
          · exact huv.false.elim
          · exact h.2.trans_lt hijz
        · exact (ht hu' hv' hj huv hvj).trans (hw hvj hjz (hweight.trans_lt hijz)).1
      · exact ht hu' hv' hq' huv hvq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Or.inl rfl
      · refine Or.inr ⟨below p hp, ?_⟩
        rcases last p hp with rfl | ⟨hpj, hweight⟩
        · exact le_rfl
        · exact (hw hpj hjz (hweight.trans_lt hijz)).2.le

/-- Interpolation turns a run into a homogeneous subset of its exact length. -/
theorem Run.realize (h : Run x w s k i j) (hw : Interpolates x w) :
    ∃ t ⊆ s, t.card = k+2 ∧ Triples x t (fun u v z => w u v < w v z) := by
  obtain ⟨t, hts, hc, ht, _⟩ := h.realize_aux hw
  exact ⟨t, hts, hc, ht⟩

end Erdos107.Upper
