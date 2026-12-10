import Submission.EGInterfaces

/-! A shortest return to a vertex inside a successor orbit is a simple directed cycle. -/

namespace EG.Split

open Finset

variable {V : Finset ℕ} {E : Edges}

/-- Positions `0, ..., len-1` in a successor orbit, with equal source vertices at
positions `len` and `0`. The edge at position `len` need not be the edge at `0`. -/
structure Segment (o : Orient E) (f : Equiv.Perm E) (s : Finset E) where
  len : ℕ
  pos : 0 < len
  edge : ℕ → E
  mem : ∀ i, edge i ∈ s
  step : ∀ i, f (edge i) = edge (i + 1)
  closes : o.src (edge len) = o.src (edge 0)
  simple : ∀ {i j}, i < len → j < len → o.src (edge i) = o.src (edge j) → i = j

/-- Minimize the length over starting edges as well, so a repetition in the
interior would itself be a shorter candidate. -/
theorem segment_exists (o : Orient E) (f : Equiv.Perm E) (s : Finset E)
    (hs : s.Nonempty) (hnext : ∀ e ∈ s, f e ∈ s) : Nonempty (Segment o f s) := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ x ∈ s, o.src ((f ^ n) x) = o.src x
  have hex : ∃ n, P n := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨orderOf f, orderOf_pos f, x, hx, by simp [pow_orderOf_eq_one]⟩
  let n := Nat.find hex
  obtain ⟨hn, x, hx, hclosed⟩ : P n := Nat.find_spec hex
  let p (i : ℕ) := (f ^ i) x
  have step (i : ℕ) : f (p i) = p (i+1) := by simp [p, pow_succ', Equiv.Perm.mul_apply]
  have mem (i : ℕ) : p i ∈ s := by
    induction i with
    | zero => simpa [p] using hx
    | succ i ih => exact step i ▸ hnext _ ih
  have not_same {i j : ℕ} (hij : i < j) (hj : j < n) : o.src (p i) ≠ o.src (p j) := by
    intro hij'
    have hpow : (f ^ (j-i)) (p i) = p j := by
      change (f ^ (j-i)) ((f ^ i) x) = (f ^ j) x
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]
    have hP : P (j-i) := ⟨by omega, p i, mem i, hpow ▸ hij'.symm⟩
    have := Nat.find_min' hex hP
    change n ≤ j-i at this
    omega
  refine ⟨⟨n, hn, p, mem, step, by simpa [p] using hclosed, ?_⟩⟩
  intro i j hi hj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (not_same hlt hj h)
  · exact heq
  · exact False.elim (not_same hgt hi h.symm)

/-- `chainEdges` of consecutive positions in an indexed vertex sequence. -/
private theorem chain_range (v : ℕ → ℕ) (k n : ℕ) :
    chainEdges ((List.range' k (n+1)).map v) =
      (List.range' k n).map (fun i => s(v i, v (i+1))) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons s(v k, v (k+1))) (ih (k+1))

private theorem ring_range (v : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (hc : v n = v 0) :
    ringEdges ((List.range n).map v) = (List.range n).map (fun i => s(v i, v (i+1))) := by
  cases n with
  | zero => omega
  | succ m =>
    have hr : ringEdges ((List.range (m+1)).map v) =
        chainEdges (((List.range (m+1)).map v) ++ [v 0]) := by
      rw [List.range_succ_eq_map]; rfl
    have hmap : (List.range ((m+1)+1)).map v = ((List.range (m+1)).map v) ++ [v 0] := by
      rw [List.range_succ, List.map_append, List.map_singleton, hc]
    rw [hr, ← hmap]
    simpa only [List.range_eq_range'] using chain_range v 0 (m+1)

namespace Segment

variable {o : Orient E} {f : Equiv.Perm E} {s : Finset E} (c : Segment o f s)

private theorem edge_nodup : ((List.range c.len).map c.edge).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj h
  exact c.simple (List.mem_range.mp hi) (List.mem_range.mp hj) (congrArg o.src h)

/-- The finite edge set, with multiplicity one certified by vertex simplicity. -/
def edges : Finset E := ⟨↑((List.range c.len).map c.edge), c.edge_nodup⟩

theorem mem_edges (e : E) : e ∈ c.edges ↔ ∃ i < c.len, c.edge i = e := by
  change e ∈ (List.range c.len).map c.edge ↔ _
  simp only [List.mem_map, List.mem_range]

theorem edges_nonempty : c.edges.Nonempty := ⟨_, (c.mem_edges _).mpr ⟨0, c.pos, rfl⟩⟩

theorem edges_subset : c.edges ⊆ s := by
  intro e he
  obtain ⟨i, _, rfl⟩ := (c.mem_edges _).mp he
  exact c.mem i

private theorem link (hf : ∀ e, o.src (f e) = o.dst e) (i : ℕ) :
    o.src (c.edge (i+1)) = o.dst (c.edge i) := by rw [← c.step]; exact hf _

private theorem length_three (hv : Valid V E) (hf : ∀ e, o.src (f e) = o.dst e) :
    3 ≤ c.len := by
  let v (i : ℕ) := o.src (c.edge i)
  have edgeEq (i : ℕ) : s(v i, v (i+1)) = (c.edge i).val := by
    simpa only [v, c.link hf] using o.edge_eq (c.edge i)
  have h01 : v 0 ≠ v 1 := (hv _ _ (edgeEq 0 ▸ (c.edge 0).property)).2.2
  have h20 : v 2 ≠ v 0 := by
    intro h
    have he : c.edge 0 = c.edge 1 := Subtype.ext <| calc
      (c.edge 0).val = s(v 0, v 1) := (edgeEq 0).symm
      _ = s(v 1, v 2) := by rw [h]; exact Sym2.eq_swap
      _ = (c.edge 1).val := edgeEq 1
    exact h01 (congrArg o.src he)
  have hp := c.pos
  have hc : v c.len = v 0 := c.closes
  by_contra! hh
  rcases (show c.len = 1 ∨ c.len = 2 by omega) with h | h
  · exact h01 (h ▸ hc).symm
  · exact h20 (h ▸ hc)

theorem good (hv : Valid V E) (hf : ∀ e, o.src (f e) = o.dst e) :
    Good (c.edges.val.map Subtype.val) := by
  let v (i : ℕ) := o.src (c.edge i)
  refine Or.inr ⟨(List.range c.len).map v, ?_, ?_, ?_⟩
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    exact fun _ hi _ hj h => c.simple (List.mem_range.mp hi) (List.mem_range.mp hj) h
  · simpa using c.length_three hv hf
  · rw [ring_range v c.len c.pos c.closes]
    change Multiset.map (fun e : E => e.val) (↑((List.range c.len).map c.edge) : Multiset E) = _
    rw [Multiset.map_coe, List.map_map]
    apply congrArg (fun l : List Edge => (↑l : Multiset Edge))
    apply List.map_congr_left
    intro i _
    change (c.edge i).val = s(o.src (c.edge i), o.src (c.edge (i+1)))
    rw [c.link hf, o.edge_eq]

end Segment
end EG.Split
