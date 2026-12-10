import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype

/-!
# Deterministic hosts for extremal graph lower bounds

The function graph has one edge for every input pair, independently of the values of
its defining function. Lower bounds obtained from such hosts at field-sized scales can
be extended to all sufficiently large vertex counts.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos571.Lower

section FunctionGraph

variable {X T Y : Type*}

/-- The bipartite graph joining `x` to `(t, f x t)` for every `t`. -/
def funGraph (f : X → T → Y) : SimpleGraph (X ⊕ (T × Y)) where
  Adj
    | .inl x, .inr u => f x u.1 = u.2
    | .inr u, .inl x => f x u.1 = u.2
    | _, _ => False
  symm := ⟨by rintro (x | u) (x' | v) h <;> exact h⟩
  loopless := ⟨by rintro (x | u) h <;> exact h⟩

variable (f : X → T → Y)

@[simp] theorem funGraph_adj_inl_inr (x : X) (u : T × Y) :
    (funGraph f).Adj (.inl x) (.inr u) ↔ f x u.1 = u.2 := Iff.rfl

@[simp] theorem funGraph_adj_inr_inl (u : T × Y) (x : X) :
    (funGraph f).Adj (.inr u) (.inl x) ↔ f x u.1 = u.2 := Iff.rfl

@[simp] theorem funGraph_not_adj_inl_inl (x x' : X) :
    ¬ (funGraph f).Adj (.inl x) (.inl x') := id

@[simp] theorem funGraph_not_adj_inr_inr (u v : T × Y) :
    ¬ (funGraph f).Adj (.inr u) (.inr v) := id

open scoped Classical in
/-- The edges are in bijection with `X × T`, without any injectivity condition on `f`. -/
theorem card_funGraph_edges [Fintype X] [Fintype T] [Fintype Y] :
    (funGraph f).edgeFinset.card = Fintype.card X * Fintype.card T := by
  classical
  let e : X × T ↪ Sym2 (X ⊕ (T × Y)) :=
    ⟨fun z => s(Sum.inl z.1, Sum.inr (z.2, f z.1 z.2)), by
      rintro ⟨x,t⟩ ⟨x',t'⟩ h
      simp at h
      exact Prod.ext h.1 h.2.1⟩
  have he (x : X) (t : T) : e (x, t) = s(Sum.inl x, Sum.inr (t, f x t)) := rfl
  have hedges : (funGraph f).edgeFinset = Finset.univ.map e := by
    ext z
    refine Sym2.ind ?_ z
    rintro (x | ⟨t,y⟩) (x' | ⟨t',y'⟩) <;>
      simp [he, Finset.mem_map, Prod.exists]
  rw [hedges, Finset.card_map, Finset.card_univ, Fintype.card_prod]

end FunctionGraph

section Padding

/-- Padding `G` by isolated vertices preserves `H`-freeness if all vertices of `H`
are incident to edges, or if `G` already has room for all vertices of `H`. -/
theorem free_map_of_card_le_or_no_isolated {U V W : Type*} [Finite W]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : V ↪ W)
    (h : Nat.card U ≤ Nat.card V ∨ ∀ u, ¬H.IsIsolated u) (hG : H.Free G) :
    H.Free (G.map e) := by
  classical
  rintro ⟨c⟩
  -- The part of a copy incident to edges must lie in the old vertex set.
  have hpre (x : H.support) : ∃ v : V, e v = c x := by
    obtain ⟨y, hxy⟩ := H.mem_support.mp x.2
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (c.toHom.map_rel' hxy)
    exact ⟨v, hv⟩
  choose d hd using hpre
  have hdinj : Function.Injective d := by
    intro x y hxy
    apply Subtype.ext
    apply c.injective
    exact (hd x).symm.trans ((congrArg e hxy).trans (hd y))
  obtain ⟨i, hi⟩ : ∃ i : U ↪ V, ∀ x : H.support, i x = d x := by
    rcases h with hcard | hno
    · -- Extend the prescribed injection of the support, moving isolated vertices as needed.
      let : Finite U := Finite.of_injective c.toHom c.injective
      let : Finite V := Finite.of_injective e e.injective
      let := Fintype.ofFinite U
      let := Fintype.ofFinite V
      obtain ⟨j⟩ : Nonempty (U ↪ V) := Function.Embedding.nonempty_of_card_le
        (by simpa only [Nat.card_eq_fintype_card] using hcard)
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : H.support => j x.val) d
        (j.injective.comp Subtype.val_injective) hdinj
      exact ⟨j.trans σ.toEmbedding, hσ⟩
    · have hmem (u : U) : u ∈ H.support := H.mem_support_iff_not_isIsolated.mpr (hno u)
      refine ⟨⟨fun u => d ⟨u, hmem u⟩, ?_⟩, fun _ => rfl⟩
      intro u v huv
      exact congrArg Subtype.val (hdinj huv)
  have hei (u : U) (hu : u ∈ H.support) : e (i u) = c u :=
    (congrArg e (hi ⟨u, hu⟩)).trans (hd ⟨u, hu⟩)
  apply hG
  refine ⟨⟨⟨i, fun {u v} huv => ?_⟩, i.injective⟩⟩
  apply (map_adj_apply (f := e)).mp
  rw [hei u huv.mem_support_left, hei v huv.mem_support_right]
  exact c.toHom.map_rel' huv

private theorem extremalNumber_le_of_padding {U : Type*} (H : SimpleGraph U)
    {m n : ℕ} (hmn : m ≤ n) (h : Nat.card U ≤ m ∨ ∀ u, ¬H.IsIsolated u) :
    extremalNumber m H ≤ extremalNumber n H := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  let e := Fin.castLEEmb hmn
  have hfree := free_map_of_card_le_or_no_isolated e (by simpa using h) hG
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := by
      simpa only [edgeFinset_card, Fintype.card_eq_nat_card] using (card_edgeFinset_map e G).symm
    _ ≤ extremalNumber n H := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

/-- With no restriction on isolated vertices, the extremal number is monotone starting at
`Nat.card U`. In particular, for `U = Fin q` this is monotonicity on `n ≥ q`. -/
theorem monotoneOn_extremalNumber {U : Type*} (H : SimpleGraph U) :
    MonotoneOn (fun n => extremalNumber n H) (Set.Ici (Nat.card U)) :=
  fun _ hm _ _ hmn => extremalNumber_le_of_padding H hmn (.inl hm)

/-- If every vertex of `H` is incident to an edge, monotonicity holds at all sizes. -/
theorem monotone_extremalNumber_of_no_isolated {U : Type*} (H : SimpleGraph U)
    (h : ∀ u, ¬H.IsIsolated u) : Monotone (fun n => extremalNumber n H) :=
  fun _ _ hmn => extremalNumber_le_of_padding H hmn (.inr h)

end Padding

/-- A bound with `2 * (p^k)^b` vertices and `(p^k)^d` edges at each sufficiently
large scale gives a lower bound of order `n^(d/b)` on the full sequence. -/
theorem isBigO_rpow_extremal_of_geometric {U : Type*} (H : SimpleGraph U) (p b d : ℕ)
    (hp : 1 < p) (hb : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop, (p ^ k) ^ d ≤ extremalNumber (2 * (p ^ k) ^ b) H) :
    (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h
  let D := p ^ b
  let K := max (Nat.card U) k₀
  let s := (d : ℝ) / b
  have hD : 1 < D := Nat.one_lt_pow hb.ne' hp
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply IsBigO.of_bound (((2 * D : ℕ) : ℝ) ^ s)
  filter_upwards [eventually_ge_atTop (2 * D ^ K)] with n hn
  -- Choose the last field-sized host that fits inside `n` vertices.
  let k := Nat.log D (n / 2)
  have hK : D ^ K ≤ n / 2 := by omega
  have hk : K ≤ k := Nat.le_log_of_pow_le hD hK
  have hn₂ : n / 2 ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < D)) hK).ne'
  have hlo : 2 * D ^ k ≤ n := by
    have : D ^ k ≤ n / 2 := Nat.pow_log_le_self D hn₂
    omega
  have hhi : n ≤ (2 * D) * D ^ k := by
    have ht : n / 2 < D ^ (k + 1) := Nat.lt_pow_succ_log_self hD _
    rw [pow_succ'] at ht
    rw [Nat.mul_assoc]
    omega
  have hsize : Nat.card U ≤ 2 * D ^ k := by
    have : Nat.card U ≤ k := (le_max_left _ _).trans hk
    have := Nat.lt_pow_self (n := k) hD
    omega
  have hscale : D ^ k = (p ^ k) ^ b := by simp [D, ← pow_mul, Nat.mul_comm]
  have hbound : (p ^ k) ^ d ≤ extremalNumber n H := by
    have hsmall := hk₀ k ((le_max_right _ _).trans hk)
    rw [← hscale] at hsmall
    exact hsmall.trans (monotoneOn_extremalNumber H hsize (hsize.trans hlo) hlo)
  have hbs : (b : ℝ) * s = d := mul_div_cancel₀ _ (by exact_mod_cast hb.ne')
  have hpow : ((D ^ k : ℕ) : ℝ) ^ s = (((p ^ k) ^ d : ℕ) : ℝ) := by
    rw [hscale, Nat.cast_pow (p ^ k) b, Nat.cast_pow (p ^ k) d,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _), hbs, Real.rpow_natCast]
  change ‖(n : ℝ) ^ s‖ ≤ ((2 * D : ℕ) : ℝ) ^ s * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ s ≤ (((2 * D : ℕ) : ℝ) * ((D ^ k : ℕ) : ℝ)) ^ s :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) hs
    _ = ((2 * D : ℕ) : ℝ) ^ s * (((p ^ k) ^ d : ℕ) : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hbound)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Interpolation for the function-graph lower-bound parameters. No connectedness or
no-isolated-vertices hypothesis on the forbidden graph is needed. -/
theorem isBigO_extremal_of_field_sizes {U : Type*} (H : SimpleGraph U) (p b a : ℕ)
    (hp : 1 < p) (ha : a ≤ b) (hb : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop,
      (p ^ k) ^ (2 * b - a) ≤ extremalNumber (2 * (p ^ k) ^ b) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  have he : 2 - (a : ℝ) / b = ((2 * b - a : ℕ) : ℝ) / b := by
    rw [Nat.cast_sub (by omega : a ≤ 2 * b), Nat.cast_mul, Nat.cast_ofNat]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
  rw [he]
  exact isBigO_rpow_extremal_of_geometric H p b (2 * b - a) hp hb h

end Erdos571.Lower
