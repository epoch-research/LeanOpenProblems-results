import Submission.EGLocal
import Submission.EGSeparator

/-!
# Sparse steps by peeling long cycles

Charge each deleted cycle to its distinct edges. The graph left over has bounded
cycle length, and hence admits a balanced separator of the required size.
-/

namespace EG
namespace Sparse

private theorem chain_vertices (l : List ℕ) : ∀ e ∈ chainEdges l, ∀ x ∈ e, x ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih b e he x hx)

private theorem chain_nodup {l : List ℕ} (hn : l.Nodup) : (chainEdges l).Nodup := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun he => ha (chain_vertices _ _ he a (Sym2.mem_mk_left ..)),
      ih b ht⟩

/-- A simple cyclic word of length at least three has no repeated undirected edge. -/
theorem ringEdges_nodup {l : List ℕ} (hn : l.Nodup) (h3 : 3 ≤ l.length) :
    (ringEdges l).Nodup := by
  match l with
  | [] | [_] | [_, _] => simp at h3
  | a :: b :: c :: t =>
    -- After the first edge we have a simple path from b to a.
    have hrot : ((b :: c :: t) ++ [a]).Nodup := List.nodup_append_comm.mpr hn
    refine List.nodup_cons.mpr ⟨?_, chain_nodup hrot⟩
    intro h
    rcases List.mem_cons.mp h with he | he
    · have ha : a ∈ s(b,c) := he ▸ Sym2.mem_mk_left a b
      apply (List.nodup_cons.mp hn).1
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> simp
    · exact (List.nodup_cons.mp hrot).1 (chain_vertices _ _ he b (Sym2.mem_mk_right ..))

private theorem length_chain_cons (a : ℕ) (t : List ℕ) : (chainEdges (a :: t)).length = t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp only [chainEdges, List.length_cons, ih]

/-- Closing a word adds precisely the edge missing from the open chain. -/
theorem length_ringEdges (l : List ℕ) : (ringEdges l).length = l.length := by
  cases l <;> simp [ringEdges, length_chain_cons]

private abbrev CycleBound (E : Edges) (u : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → (∀ e ∈ ringEdges l, e ∈ E) → l.length ≤ u

/-- The deleted edges are exactly paid for, with at least `u + 1` distinct
edges per unit of cost. -/
private theorem peel (u : ℕ) (E : Edges) :
    ∃ (D : Edges) (k : ℕ), D ⊆ E ∧ Cost D.val k ∧ k * (u + 1) ≤ D.card ∧
      CycleBound (E \ D) u := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : CycleBound E u
    · exact ⟨∅, 0, by simp, Cost.zero, by simp, by simpa using h⟩
    unfold CycleBound at h
    push Not at h
    obtain ⟨l, hn, h3, hin, hlong⟩ := h
    let C : Edges := ⟨↑(ringEdges l), ringEdges_nodup hn h3⟩
    have hC : C ⊆ E := fun e he => hin e he
    have hcard : C.card = l.length := length_ringEdges l
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    have good : Good C.val := Or.inr ⟨l, hn, h3, rfl⟩
    have costC : Cost C.val 1 := ⟨{C.val}, by simpa using good, by simp, by simp⟩
    obtain ⟨D, k, hD, costD, hk, hrest⟩ := ih (E \ C) (Finset.sdiff_ssubset hC hne)
    have hd : Disjoint C D := Finset.disjoint_sdiff.mono_right hD
    refine ⟨C ∪ D, 1 + k, Finset.union_subset hC (hD.trans Finset.sdiff_subset),
      costC.union_of_disjoint costD hd, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, add_mul, one_mul, hcard]
      exact Nat.add_le_add hlong hk
    · rwa [show E \ (C ∪ D) = (E \ C) \ D by ext; simp [and_assoc]]

open Filter in
private theorem large_sizes : ∃ N : ℕ, ∀ n ≥ N, 1000 * (logSize n)^2 ≤ (n : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1 / 4000) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [h.natCast_atTop, eventually_ge_atTop (4000 : ℕ)] with n hlog hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] at hlog
  have hn' : (4000 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logSize
  nlinarith only [hlog, hn', sq_nonneg (Real.log (n : ℝ) - 1)]

/-- The two sides of the floor estimate pay for the separator and the cycles,
respectively. Write `b = (1 + log n)²` so the sparsity assumption is `m b² < n²`. -/
private theorem cutoff {n m : ℕ} (hlarge : 1000 * (logSize n)^2 ≤ (n : ℝ))
    (hnd : ¬Dense n m) :
    ∃ u : ℕ, 100 * ((u : ℝ) + 1) * (logSize n)^2 ≤ n ∧
      ∀ k : ℕ, k * (u + 1) ≤ m → (k : ℝ) * (logSize n)^2 ≤ 1000 * (n : ℝ) := by
  let b := (logSize n)^2
  have hL : 0 < logSize n := by unfold logSize; linarith [Real.log_natCast_nonneg n]
  have hb : 0 < b := sq_pos_of_pos hL
  have hden : 0 < 1000 * b := by positivity
  have hn : 0 < (n : ℝ) := hden.trans_le hlarge
  let u : ℕ := ⌊(n : ℝ) / (1000 * b)⌋₊
  have hu : (u : ℝ) * (1000 * b) ≤ n :=
    (le_div_iff₀ hden).mp (Nat.floor_le (by positivity))
  have hu' : (n : ℝ) ≤ ((u : ℝ) + 1) * (1000 * b) :=
    (div_le_iff₀ hden).mp (Nat.lt_floor_add_one _).le
  refine ⟨u, ?_, ?_⟩
  · change 100 * ((u : ℝ) + 1) * b ≤ n
    change 1000 * b ≤ (n : ℝ) at hlarge
    nlinarith only [hu, hlarge, hn.le]
  · intro k hk
    have hk' : (k : ℝ) * ((u : ℝ) + 1) ≤ m := by exact_mod_cast hk
    have hd : (m : ℝ) * b^2 ≤ (n : ℝ)^2 := by
      unfold Dense at hnd
      simpa only [b, ← pow_mul] using (lt_of_not_ge hnd).le
    change (k : ℝ) * b ≤ 1000 * (n : ℝ)
    refine le_of_mul_le_mul_right ?_ hn
    calc
      (k : ℝ) * b * n ≤ k * b * (((u : ℝ) + 1) * (1000 * b)) := by gcongr
      _ = (k * ((u : ℝ) + 1)) * b^2 * 1000 := by ring
      _ ≤ (m : ℝ) * b^2 * 1000 := by gcongr
      _ ≤ (n : ℝ)^2 * 1000 := by gcongr
      _ = 1000 * n * n := by ring

end Sparse

open Sparse in
/-- A sparse valid graph admits a balanced two-child patch, using the long
cycles as paid pieces and the separator in the residual graph as its mark. -/
theorem sparse_steps : SparseSteps := by
  classical
  obtain ⟨N, hN⟩ := large_sizes
  refine ⟨1000, N, ?_⟩
  intro V E hv hn hnd
  obtain ⟨u, hmark, hprice⟩ := cutoff (hN _ hn) hnd
  obtain ⟨D, k, hD, paid, hk, short⟩ := peel u E
  obtain ⟨L, R, S, hV, hLR, -, -, hcut, hL, hR, hS⟩ :=
    exists_balanced_separator_of_cycle_bound V (E \ D) u short
  have hlr : L ∪ R ⊆ V := hV ▸ Finset.subset_union_left
  have hs : S ⊆ V := hV ▸ Finset.subset_union_right
  have side {v : ℕ} (hvV : v ∈ V) (hvS : v ∉ S) : v ∈ L ∨ v ∈ R := by
    rw [← hV] at hvV
    exact Finset.mem_union.mp ((Finset.mem_union.mp hvV).resolve_right hvS)
  let p : Patch V E := {
    mark := S
    used := D
    price := k
    kids := [L, R]
    mark_sub := hs
    used_sub := hD
    paid := paid
    kids_sub := by
      simpa using And.intro (Finset.subset_union_left.trans hlr) (Finset.subset_union_right.trans hlr)
    covers := by
      intro x y he
      refine or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hx =>
        or_iff_not_imp_left.mpr fun hy => ?_
      have hre : s(x,y) ∈ E \ D := Finset.mem_sdiff.mpr ⟨he, hu⟩
      obtain ⟨hxV, hyV, -⟩ := hv x y he
      rcases side hxV hx with hxL | hxR <;> rcases side hyV hy with hyL | hyR
      · exact ⟨L, by simp, hxL, hyL⟩
      · exact (hcut x hxL y hyR hre).elim
      · exact (hcut y hyL x hxR (Sym2.eq_swap ▸ hre)).elim
      · exact ⟨R, by simp, hxR, hyR⟩ }
  refine ⟨p, ?_, ?_, hprice k (hk.trans (Finset.card_le_card hD)), ?_⟩
  · simpa [p] using And.intro hL hR
  · have hsum : L.card + R.card ≤ V.card := by
      rw [← Finset.card_union_of_disjoint hLR]
      exact Finset.card_le_card hlr
    change (L.card - 1) + ((R.card - 1) + 0) ≤ V.card - 1
    omega
  · have hs' : (S.card : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hS
    calc
      100 * (S.card : ℝ) * (logSize V.card)^2 ≤ 100 * ((u : ℝ) + 1) * (logSize V.card)^2 := by gcongr
      _ ≤ _ := hmark

end EG
