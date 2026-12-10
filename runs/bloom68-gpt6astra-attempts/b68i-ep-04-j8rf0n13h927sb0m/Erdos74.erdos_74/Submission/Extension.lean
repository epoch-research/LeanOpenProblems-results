import Submission.Heights
import Submission.Seam
import Submission.SignedConstraints

/-!
# Extending a homomorphism after finitely many edge deletions

The endpoints of the deleted edges are moved away from the seam of the old odd
cycle. Signed constraints prescribe binary heights on these endpoints. Two
truncated integer ramps certify separation from the seam, so the integer
separator extends the prescribed heights to all vertices.
-/

namespace Erdos74Proof

open SimpleGraph

private theorem extension_size_bound {w k d : ℕ} (hw : w ≤ 2 * k) :
    2 * (w + w ^ 2) * d ≤ 100 * (k + 1) ^ 3 * d := by
  apply Nat.mul_le_mul_right d
  calc
    2 * (w + w ^ 2) ≤ 2 * (2 * k + (2 * k) ^ 2) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hw (Nat.pow_le_pow_left hw 2))
    _ ≤ 100 * (k + 1) ^ 3 := by nlinarith [Nat.zero_le (k ^ 3)]

private theorem extension_cycle_parity_ne {q : ℕ} (hq : Odd q)
    {a b : Fin q} (hab : (cycleGraph q).Adj a b)
    (hpar : a.val % 2 ≠ b.val % 2) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  have hqm := Nat.odd_iff.mp hq
  rcases cycleGraph_adj_val_cases hab with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    apply hpar
    omega
  · exfalso
    apply hpar
    omega

private theorem extension_cycle_parity_eq {q : ℕ}
    {a b : Fin q} (hab : (cycleGraph q).Adj a b)
    (hpar : a.val % 2 = b.val % 2) :
    (a.val = 0 ∧ b.val = q - 1) ∨ (b.val = 0 ∧ a.val = q - 1) := by
  rcases cycleGraph_adj_val_cases hab with h | h | h | h
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr h

private theorem extension_fin_two_ne_cases {a b : Fin 2} (h : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Extend a homomorphism from the graph with finitely many edges deleted to a
smaller odd cycle, provided the original graph has no sufficiently short odd
closed walk. -/
theorem odd_cycle_extension {V : Type*} (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (d q : ℕ) (hk : 0 < F.card) (hd : 2 ≤ d) (heven : Even d)
    (hq : Odd q) (hcard : 4 * F.card * d < q)
    (hshort : ¬ ShortOdd G (100 * (F.card + 1) ^ 3 * d))
    (hc : Nonempty ((G.deleteEdges (F : Set (Sym2 V))) →g cycleGraph q)) :
    Nonempty (G →g cycleGraph (d + 1)) := by
  classical
  let W : Finset V := F.biUnion Sym2.toFinset
  have hWcard : W.card ≤ 2 * F.card := by
    calc
      W.card ≤ F.card * 2 := Finset.card_biUnion_le_card_mul F Sym2.toFinset 2
        (fun e he => (Sym2.card_toFinset_of_not_isDiag e
          (G.not_isDiag_of_mem_edgeSet (hF he))).le)
      _ = 2 * F.card := Nat.mul_comm _ _
  have hFW {u v : V} (huv : s(u, v) ∈ F) : u ∈ W ∧ v ∈ W := by
    constructor
    · exact Finset.mem_biUnion.mpr ⟨s(u, v), huv, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨s(u, v), huv, by simp⟩
  have hdq : d ≤ q - 1 := by
    have hm : d ≤ 4 * F.card * d := by
      calc
        d = 1 * d := (one_mul d).symm
        _ ≤ 4 * F.card * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hremote : 2 * W.card * d < q := by
    calc
      2 * W.card * d ≤ 2 * (2 * F.card) * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hWcard)
      _ = 4 * F.card * d := by ring
      _ < q := hcard
  obtain ⟨c⟩ := hc
  obtain ⟨c', hc', hcenter⟩ := exists_remote_cycleGraph_seam W (fun v => c v) hremote
  have hold {u v : V} (huv : G.Adj u v) (hf : s(u, v) ∉ F) :
      (cycleGraph q).Adj (c' u) (c' v) :=
    hc' u v (c.map_adj (deleteEdges_adj.mpr ⟨huv, hf⟩))
  let σ : V → Fin 2 := fun v => ⟨(c' v).val % 2, Nat.mod_lt _ (by decide)⟩
  let P : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ σ u ≠ σ v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun v h => G.irrefl h.1⟩ }
  let R : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∈ F ∧ σ u = σ v
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,
        h.2.2.symm⟩⟩
      loopless := ⟨fun v h => G.irrefl h.1⟩ }
  have hsigned : ¬ ShortOdd G (2 * (W.card + W.card ^ 2) * d) := by
    rintro ⟨v, p, hpodd, hplen⟩
    exact hshort ⟨v, p, hpodd, hplen.trans (extension_size_bound hWcard)⟩
  obtain ⟨a, haR, haP⟩ := signed_constraints G P R W d hd σ
    (fun _ _ h => h.1) (fun _ _ h => h.1)
    (fun _ _ h => h.2) (fun _ _ h => h.2.2)
    (fun _ _ h => hFW h.2.1) hsigned
  let r0 : V → ℕ := fun v => min d (c' v).val
  let r1 : V → ℕ := fun v => min d (q - 1 - (c' v).val)
  have hramps (v : V) (hv : v ∈ W) : r0 v = d ∧ r1 v = d := by
    obtain ⟨hlo, hhi⟩ := hcenter v hv
    have hval := (c' v).isLt
    constructor
    · exact min_eq_left hlo
    · exact min_eq_left (by omega)
  have hramp_step (u v : V) (huv : P.Adj u v) :
      r0 u ≤ r0 v + 1 ∧ r1 u ≤ r1 v + 1 := by
    by_cases hf : s(u, v) ∈ F
    · obtain ⟨hu, hv⟩ := hFW hf
      rw [(hramps u hu).1, (hramps v hv).1, (hramps u hu).2, (hramps v hv).2]
      exact ⟨Nat.le_succ d, Nat.le_succ d⟩
    · have hp : (c' u).val % 2 ≠ (c' v).val % 2 := by
        intro h
        exact huv.2 (Fin.ext h)
      have hcases := extension_cycle_parity_ne hq (hold huv.1 hf) hp
      have hu := (c' u).isLt
      have hv := (c' v).isLt
      dsimp only [r0, r1]
      rcases hcases with h | h <;> constructor <;> omega
  have hr0 {u v : V} (p : P.Walk u v) : r0 u ≤ r0 v + p.length :=
    walk_height_bound P r0 (fun x y h => (hramp_step x y h).1) p
  have hr1 {u v : V} (p : P.Walk u v) : r1 u ≤ r1 v + p.length :=
    walk_height_bound P r1 (fun x y h => (hramp_step x y h).2) p
  let Z0 : Set V := {v | (c' v).val = 0 ∨ (v ∈ W ∧ a v = 0)}
  let Z1 : Set V := {v | (c' v).val = q - 1 ∨ (v ∈ W ∧ a v = 1)}
  have hsep : ∀ x ∈ Z1, ∀ z ∈ Z0, ∀ p : P.Walk x z, d ≤ p.length := by
    intro x hx z hz p
    rcases hx with hx | ⟨hx, hax⟩ <;> rcases hz with hz | ⟨hz, haz⟩
    · have h := hr0 p
      simpa only [r0, hx, hz, min_eq_left hdq, Nat.min_zero, Nat.zero_add] using h
    · have h := hr1 p.reverse
      rw [(hramps z hz).2] at h
      simpa only [r1, hx, Nat.sub_self, Nat.min_zero, Nat.zero_add,
        Walk.length_reverse] using h
    · have h := hr0 p
      rw [(hramps x hx).1] at h
      simpa only [r0, hz, Nat.min_zero, Nat.zero_add] using h
    · by_contra hlen
      have heq := haP x hx z hz p (by omega)
      rw [hax, haz] at heq
      exact (by decide : (1 : Fin 2) ≠ 0) heq
  obtain ⟨H, _hcap, hzero, hone, hstep⟩ := integer_separator P d Z0 Z1 hsep
  apply hom_of_integer_heights G hd heven (fun v => (σ v).val) H
    (fun v => (σ v).isLt)
  intro u v huv
  by_cases hs : σ u = σ v
  · right
    refine ⟨congrArg Fin.val hs, ?_⟩
    by_cases hf : s(u, v) ∈ F
    · have hRuv : R.Adj u v := ⟨huv, hf, hs⟩
      obtain ⟨hu, hv⟩ := hFW hf
      rcases extension_fin_two_ne_cases (haR hRuv) with ⟨hau, hav⟩ | ⟨hau, hav⟩
      · exact Or.inl ⟨hzero u (Or.inr ⟨hu, hau⟩), hone v (Or.inr ⟨hv, hav⟩)⟩
      · exact Or.inr ⟨hone u (Or.inr ⟨hu, hau⟩), hzero v (Or.inr ⟨hv, hav⟩)⟩
    · have hpar : (c' u).val % 2 = (c' v).val % 2 := congrArg Fin.val hs
      rcases extension_cycle_parity_eq (hold huv hf) hpar with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl ⟨hzero u (Or.inl hu), hone v (Or.inl hv)⟩
      · exact Or.inr ⟨hone u (Or.inl hu), hzero v (Or.inl hv)⟩
  · left
    exact ⟨fun h => hs (Fin.ext h), hstep u v ⟨huv, hs⟩⟩

end Erdos74Proof

