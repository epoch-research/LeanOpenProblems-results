import Mathlib

/-!
# Physical nominations and blocks of a pole layer

Finite interface for `104quantgenus/Layers.md`. `P` is the common type of physical
pins and `E` indexes distinct sites, each with one nominated triple. A partition
key is *not* a pin. Tick `k` at `v` represents the interior of the interval from
`k/2` to `(k+1)/2` in the original depth coordinate. Counts of ticks are thus
in doubled length units, including at pole order one.
-/

namespace Audit104.PoleLayer
open Finset
open scoped Classical
noncomputable section

/-- Three disjoint physical roles. The pair projections are injective on the
site list, not merely injective within one class or at one place. -/
structure Table (P E : Type*) where
  hubs : Finset P
  lefts : Finset P
  rights : Finset P
  hl : Disjoint hubs lefts
  hr : Disjoint hubs rights
  lr : Disjoint lefts rights
  p : E → P
  q : E → P
  r : E → P
  p_mem : ∀ e, p e ∈ hubs
  q_mem : ∀ e, q e ∈ lefts
  r_mem : ∀ e, r e ∈ rights
  pq_inj : Function.Injective (fun e ↦ (p e, q e))
  pr_inj : Function.Injective (fun e ↦ (p e, r e))
  qr_inj : Function.Injective (fun e ↦ (q e, r e))

variable {P E V K : Type*}

namespace Table
variable (T : Table P E)

def ends := T.lefts ∪ T.rights
def pins := T.hubs ∪ T.ends
def edge (e : E) := (T.q e, T.r e)

theorem q_end (e : E) : T.q e ∈ T.ends := mem_union_left _ (T.q_mem e)
theorem r_end (e : E) : T.r e ∈ T.ends := mem_union_right _ (T.r_mem e)
theorem qr_ne (e : E) : T.q e ≠ T.r e :=
  fun h ↦ Finset.disjoint_left.mp T.lr (T.q_mem e) (h ▸ T.r_mem e)

theorem disjoint_ends : Disjoint T.hubs T.ends := disjoint_union_right.mpr ⟨T.hl, T.hr⟩

theorem sites_le [Fintype E] : Fintype.card E ≤ T.ends.card ^ 2 := by
  rw [sq, ← card_product, ← card_univ]
  exact card_le_card_of_injOn T.edge (fun e _ ↦ mem_product.mpr ⟨T.q_end e, T.r_end e⟩)
    T.qr_inj.injOn

/-- Mixed orders are tested at one place on the fixed nomination. -/
def Mixed (ord : V → E → P → ℤ) (v : V) (e : E) : Prop :=
  ¬ (ord v e (T.p e) = ord v e (T.q e) ∧ ord v e (T.q e) = ord v e (T.r e))

end Table

/-- Valuation-free input. The integers `pole` and `contact` are in ordinary,
not doubled, units. The contact test is only for *different* physical endpoints.
`follow e` is a set of places, with no repetitions. Of the stronger geometric
follow conclusions we need only mixedness and `pole ≤ contact` on that list. -/
structure Model (T : Table P E) (V K : Type*) where
  pole : V → P → ℕ
  contact : V → P → P → ℕ
  label : V × ℕ → P → K
  label_spec : ∀ l i, i ∈ T.ends → ∀ j, j ∈ T.ends → i ≠ j →
    (label l i = label l j ↔ l.2 < 2 * contact l.1 i j)
  order : V → E → P → ℤ
  follow : E → Finset V
  follow_mixed : ∀ e v, v ∈ follow e → T.Mixed order v e
  follow_contact : ∀ e v, v ∈ follow e → pole v (T.p e) ≤ contact v (T.q e) (T.r e)

namespace Model
variable {T : Table P E} (D : Model T V K)

/-- A hub is polar on this tick independently of which sites pay there. -/
def polar (l : V × ℕ) := T.hubs.filter fun p ↦ l.2 < 2 * D.pole l.1 p
/-- One fiber in the partition of the *union* of endpoint lists. -/
def cluster (l : V × ℕ) (b : K) := T.ends.filter fun i ↦ D.label l i = b
def keys (l : V × ℕ) := T.ends.image (D.label l)
def key (l : V × ℕ) (e : E) := D.label l (T.q e)
def u (l : V × ℕ) := (D.polar l).card
def c (l : V × ℕ) (b : K) := (D.cluster l b).card

/-- `d/2 < t < d` on the followed places, up to measure-zero boundaries. -/
def Pays (l : V × ℕ) (e : E) : Prop :=
  l.1 ∈ D.follow e ∧ D.pole l.1 (T.p e) ≤ l.2 ∧ l.2 < 2 * D.pole l.1 (T.p e)

variable [Fintype E]
def paying (l : V × ℕ) := univ.filter (D.Pays l)
def block (l : V × ℕ) (b : K) := (D.paying l).filter fun e ↦ D.key l e = b
def m (l : V × ℕ) (b : K) := (D.block l b).card

/-- Mixed nominations in the entire subtable induced by the physical pin set `S`.
There is no depth index, partition key or polar list in this definition. -/
def mixedOn (v : V) (S : Finset P) : Finset E := univ.filter fun e ↦
  T.Mixed D.order v e ∧ T.p e ∈ S ∧ T.q e ∈ S ∧ T.r e ∈ S

/-- The ordinary hereditary one-place input. No aspect-ratio-dependent version
and no monotonicity of the envelope `F` are needed. -/
def OnePlace (F : ℕ → ℝ) : Prop := ∀ v S, S ⊆ T.pins → ((D.mixedOn v S).card : ℝ) ≤ F S.card

theorem block_support {l : V × ℕ} {b : K} {e : E} (h : e ∈ D.block l b) :
    T.p e ∈ D.polar l ∧ T.q e ∈ D.cluster l b ∧ T.r e ∈ D.cluster l b ∧
    T.Mixed D.order l.1 e := by
  obtain ⟨he, hk⟩ := mem_filter.mp h
  obtain ⟨hv, _, ht⟩ : D.Pays l e := (mem_filter.mp he).2
  have hqr := (D.label_spec l _ (T.q_end e) _ (T.r_end e) (T.qr_ne e)).2
    (ht.trans_le (Nat.mul_le_mul_left 2 (D.follow_contact e _ hv)))
  exact ⟨mem_filter.mpr ⟨T.p_mem e, ht⟩, mem_filter.mpr ⟨T.q_end e, hk⟩,
    mem_filter.mpr ⟨T.r_end e, hqr.symm.trans hk⟩, D.follow_mixed e _ hv⟩

theorem two_le_c {l : V × ℕ} {b : K} {e : E} (he : e ∈ D.block l b) : 2 ≤ D.c l b := by
  obtain ⟨_, hq, hr, _⟩ := D.block_support he
  exact one_lt_card.mpr ⟨_, hq, _, hr, T.qr_ne e⟩

theorem m_le_sq (l : V × ℕ) (b : K) : D.m l b ≤ D.c l b ^ 2 := by
  unfold m c
  rw [sq, ← card_product]
  apply card_le_card_of_injOn T.edge _ T.qr_inj.injOn
  intro e he
  exact mem_product.mpr ⟨(D.block_support he).2.1, (D.block_support he).2.2.1⟩

theorem m_le_uc (l : V × ℕ) (b : K) : D.m l b ≤ D.u l * D.c l b := by
  unfold m u c
  rw [← card_product]
  apply card_le_card_of_injOn (fun e ↦ (T.p e, T.q e)) _ T.pq_inj.injOn
  intro e he
  exact mem_product.mpr ⟨(D.block_support he).1, (D.block_support he).2.1⟩

theorem m_le_onePlace {F : ℕ → ℝ} (hF : D.OnePlace F) (l : V × ℕ) (b : K) :
    (D.m l b : ℝ) ≤ F (D.u l + D.c l b) := by
  let S := D.polar l ∪ D.cluster l b
  have hdis : Disjoint (D.polar l) (D.cluster l b) :=
    T.disjoint_ends.mono (filter_subset ..) (filter_subset ..)
  have hcard : S.card = D.u l + D.c l b := card_union_of_disjoint hdis
  have hsub : D.block l b ⊆ D.mixedOn l.1 S := by
    intro e he
    obtain ⟨hp, hq, hr, hm⟩ := D.block_support he
    exact mem_filter.mpr ⟨mem_univ _, hm, mem_union_left _ hp, mem_union_right _ hq,
      mem_union_right _ hr⟩
  rw [← hcard]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hF l.1 S
    (union_subset_union (filter_subset ..) (filter_subset ..)))

/-- Interpolate the endpoint-pair bound with the *ordinary* hereditary bound at
`u+c`. The right hand side has no `u²` term. -/
theorem m_le_tail_cost {F : ℕ → ℝ} (hop : D.OnePlace F) {L : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ N ≥ L, F N ≤ δ^2 * (N : ℝ)^2) (l : V × ℕ) (b : K)
    (hbig : L ≤ max (D.c l b) (D.u l)) :
    (D.m l b : ℝ) ≤ δ * ((D.c l b : ℝ) * (D.c l b + D.u l : ℝ)) := by
  let s : ℝ := D.c l b + D.u l
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h₁ : (D.m l b : ℝ) ≤ (D.c l b : ℝ)^2 := by exact_mod_cast D.m_le_sq l b
  have h₂ : (D.m l b : ℝ) ≤ (δ*s)^2 := by
    have h := (D.m_le_onePlace hop l b).trans (hF _ (by omega))
    simpa only [Nat.cast_add, add_comm (D.u l : ℝ), mul_pow, s] using h
  change _ ≤ δ * ((D.c l b : ℝ) * s)
  rw [mul_left_comm δ]
  by_cases hc : (D.c l b : ℝ) ≤ δ*s
  · apply h₁.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · apply h₂.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hc) (mul_nonneg hδ hs)

end Model
end
end Audit104.PoleLayer
