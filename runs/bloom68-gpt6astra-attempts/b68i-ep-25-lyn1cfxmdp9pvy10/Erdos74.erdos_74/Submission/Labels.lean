import Submission.Basic

/-!
# Approximate odd-integer labels

Restoring one edge in a graph with no short odd closed walk increases the
approximation error from `ε` to at most `2 * ε + 1 / L`. The correction
uses the ordinary graph distance in the graph with that edge deleted.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u} {G H : SimpleGraph V} {ε δ : ℚ}

/-- Increasing the allowed error preserves an approximate coloring. -/
theorem ApproxColor.mono (h : ApproxColor G ε) (hεδ : ε ≤ δ) : ApproxColor G δ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun u v huv ↦ (hp u v huv).imp fun _ hz ↦ hz.trans hεδ⟩

/-- Restricting to a subgraph preserves an approximate coloring. -/
theorem ApproxColor.antitone (h : ApproxColor H ε) (hGH : G ≤ H) :
    ApproxColor G ε := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun u v huv ↦ hp u v (hGH huv)⟩

/-- A bipartite graph has an exact odd-integer labeling. -/
theorem approxColor_of_isBipartite (h : G.IsBipartite) : ApproxColor G 0 := by
  obtain ⟨c⟩ := h
  refine ⟨fun v ↦ ((c v).val : ℚ), ?_⟩
  intro u v huv
  have hne := c.valid huv
  generalize hcu : c u = cu at hne ⊢
  generalize hcv : c v = cv at hne ⊢
  fin_cases cu <;> fin_cases cv
  · exact (hne rfl).elim
  · exact ⟨0, by norm_num [hcu, hcv]⟩
  · exact ⟨-1, by norm_num [hcu, hcv]⟩
  · exact (hne rfl).elim

/-- The error in an odd-integer difference is unchanged on reversing an edge. -/
theorem odd_error_symm {a b η : ℚ}
    (h : ∃ z : ℤ, |b - a - (2 * (z : ℚ) + 1)| ≤ η) :
    ∃ z : ℤ, |a - b - (2 * (z : ℚ) + 1)| ≤ η := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-z - 1, ?_⟩
  rw [show a - b - (2 * ((-z - 1 : ℤ) : ℚ) + 1) =
    -(b - a - (2 * (z : ℚ) + 1)) by push_cast; ring, abs_neg]
  exact hz

/-- Errors add along a walk; the integer part has the parity of its length. -/
theorem approxLabel_walk {p : V → ℚ}
    (hp : ∀ u v, G.Adj u v → ∃ z : ℤ, |p v - p u - (2 * (z : ℚ) + 1)| ≤ ε)
    {u v : V} (w : G.Walk u v) :
    ∃ z : ℤ, |p v - p u - (2 * (z : ℚ) + (w.length : ℚ))| ≤
      (w.length : ℚ) * ε := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | @cons u v w huv q ih =>
    obtain ⟨a, ha⟩ := hp u v huv
    obtain ⟨b, hb⟩ := ih
    refine ⟨a + b, ?_⟩
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, Int.cast_add]
    calc
      |p w - p u - (2 * ((a : ℚ) + (b : ℚ)) + ((q.length : ℚ) + 1))| =
          |(p v - p u - (2 * (a : ℚ) + 1)) +
            (p w - p v - (2 * (b : ℚ) + (q.length : ℚ)))| := by congr 1; ring
      _ ≤ |p v - p u - (2 * (a : ℚ) + 1)| +
          |p w - p v - (2 * (b : ℚ) + (q.length : ℚ))| := abs_add_le _ _
      _ ≤ ε + (q.length : ℚ) * ε := add_le_add ha hb
      _ = ((q.length : ℚ) + 1) * ε := by ring

/-- Rational-valued distance from a fixed vertex changes by at most one on an edge.
This also holds in components not containing the fixed vertex, where `dist` is zero. -/
theorem rat_dist_lipschitz (u : V) {x y : V} (hxy : G.Adj x y) :
    |(G.dist u y : ℚ) - (G.dist u x : ℚ)| ≤ 1 := by
  have hxy' : G.dist u y ≤ G.dist u x + 1 := by
    simpa only [dist_eq_one_iff_adj.mpr hxy] using hxy.reachable.dist_triangle_right u
  have hyx' : G.dist u x ≤ G.dist u y + 1 := by
    simpa only [dist_eq_one_iff_adj.mpr hxy.symm] using
      hxy.symm.reachable.dist_triangle_right u
  have h₁ : (G.dist u y : ℚ) ≤ (G.dist u x : ℚ) + 1 := by exact_mod_cast hxy'
  have h₂ : (G.dist u x : ℚ) ≤ (G.dist u y : ℚ) + 1 := by exact_mod_cast hyx'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every rational number is within one of an odd integer. -/
theorem rat_exists_odd_near (a : ℚ) :
    ∃ z : ℤ, |a - (2 * (z : ℚ) + 1)| ≤ 1 := by
  refine ⟨⌊a / 2⌋, ?_⟩
  have h₁ := Int.floor_le (a / 2)
  have h₂ := Int.lt_floor_add_one (a / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- It suffices to check the deleted graph and one orientation of the restored edge. -/
theorem approxColor_of_delete_label {u v : V} {η : ℚ} (p : V → ℚ)
    (hp : ∀ x y, (G.deleteEdges {s(u, v)}).Adj x y →
      ∃ z : ℤ, |p y - p x - (2 * (z : ℚ) + 1)| ≤ η)
    (huv : ∃ z : ℤ, |p v - p u - (2 * (z : ℚ) + 1)| ≤ η) :
    ApproxColor G η := by
  refine ⟨p, fun x y hxy ↦ ?_⟩
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact odd_error_symm huv
  · exact hp x y (by simpa only [deleteEdges_adj, Set.mem_singleton_iff] using And.intro hxy he)

/-- When the deleted edge joins distinct components, a constant translation on one
component restores it exactly, without changing any other edge difference. -/
theorem approx_restore_unreachable (hε : 0 ≤ ε) (u v : V)
    (hnr : ¬(G.deleteEdges {s(u, v)}).Reachable u v)
    (h : ApproxColor (G.deleteEdges {s(u, v)}) ε) : ApproxColor G ε := by
  classical
  let J := G.deleteEdges {s(u, v)}
  obtain ⟨p, hp⟩ := h
  let q : V → ℚ := fun x ↦ p x + if J.Reachable v x then p u + 1 - p v else 0
  apply approxColor_of_delete_label q
  · intro x y hxy
    have hreach : J.Reachable v x ↔ J.Reachable v y :=
      ⟨fun hx ↦ hx.trans hxy.reachable, fun hy ↦ hy.trans hxy.symm.reachable⟩
    obtain ⟨z, hz⟩ := hp x y hxy
    refine ⟨z, ?_⟩
    dsimp only [q]
    rw [hreach]
    simpa only [add_sub_add_right_eq_sub] using hz
  · have hnu : ¬J.Reachable v u := fun hvu ↦ hnr hvu.symm
    refine ⟨0, ?_⟩
    have hdiff : q v - q u - (2 * ((0 : ℤ) : ℚ) + 1) = 0 := by
      simp only [q, Reachable.rfl, hnu, if_true, if_false, add_zero,
        Int.cast_zero, mul_zero, zero_add]
      ring
    simpa only [hdiff, abs_zero] using hε

/-- A linear distance correction with rate `t` restores the edge with error `|t|`,
and increases the error on every old edge by at most `|t|`. -/
theorem approx_restore_of_rate (hε : 0 ≤ ε) {u v : V} (p : V → ℚ)
    (hp : ∀ x y, (G.deleteEdges {s(u, v)}).Adj x y →
      ∃ z : ℤ, |p y - p x - (2 * (z : ℚ) + 1)| ≤ ε)
    (k : ℤ) (t : ℚ)
    (ht : p v - p u - (2 * (k : ℚ) + 1) =
      t * (((G.deleteEdges {s(u, v)}).dist u v : ℚ) + 1)) :
    ApproxColor G (ε + |t|) := by
  let J := G.deleteEdges {s(u, v)}
  let q : V → ℚ := fun x ↦ p x - t * (J.dist u x : ℚ)
  apply approxColor_of_delete_label q
  · intro x y hxy
    obtain ⟨z, hz⟩ := hp x y hxy
    refine ⟨z, ?_⟩
    have heq : q y - q x - (2 * (z : ℚ) + 1) =
        (p y - p x - (2 * (z : ℚ) + 1)) -
          t * ((J.dist u y : ℚ) - (J.dist u x : ℚ)) := by dsimp [q]; ring
    rw [heq]
    calc
      |(p y - p x - (2 * (z : ℚ) + 1)) -
          t * ((J.dist u y : ℚ) - (J.dist u x : ℚ))| ≤
          |p y - p x - (2 * (z : ℚ) + 1)| +
            |t * ((J.dist u y : ℚ) - (J.dist u x : ℚ))| := abs_sub _ _
      _ = |p y - p x - (2 * (z : ℚ) + 1)| +
          |t| * |(J.dist u y : ℚ) - (J.dist u x : ℚ)| := by rw [abs_mul]
      _ ≤ ε + |t| * 1 := add_le_add hz
        (mul_le_mul_of_nonneg_left (rat_dist_lipschitz u hxy) (abs_nonneg t))
      _ = ε + |t| := by ring
  · refine ⟨k, ?_⟩
    have heq : q v - q u - (2 * (k : ℚ) + 1) = t := by
      dsimp only [q]
      rw [dist_self]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      change p v - p u - (2 * (k : ℚ) + 1) = t * ((J.dist u v : ℚ) + 1) at ht
      nlinarith only [ht]
    rw [heq]
    exact le_add_of_nonneg_left hε

/-- Restoring one edge doubles the approximation error and adds at most `1 / L`.

For reachable endpoints, an odd shortest path controls the label error by its
length times `ε`.  An even shortest path, together with the restored edge,
would be an odd closed walk; consequently its length plus one exceeds `L`.
In that case rounding to an odd integer gives the required correction rate. -/
theorem approx_restore_one (L : ℕ) (hL : 0 < L) (hshort : ShortOddFree G L)
    (hε : 0 ≤ ε) (e : Sym2 V) :
    ApproxColor (G.deleteEdges {e}) ε → ApproxColor G (2 * ε + 1 / (L : ℚ)) := by
  classical
  have hLq : 0 < (L : ℚ) := by exact_mod_cast hL
  have hinv : 0 ≤ 1 / (L : ℚ) := by positivity
  have hεδ : ε ≤ 2 * ε + 1 / (L : ℚ) := by linarith
  refine Sym2.inductionOn e ?_
  intro u v h
  by_cases hadj : G.Adj u v
  · let J := G.deleteEdges {s(u, v)}
    by_cases hr : J.Reachable u v
    · obtain ⟨p, hp⟩ := h
      obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
      have hD : 0 < (J.dist u v : ℚ) + 1 := by positivity
      have restore (k : ℤ)
          (hk : |p v - p u - (2 * (k : ℚ) + 1)| / ((J.dist u v : ℚ) + 1) ≤
            ε + 1 / (L : ℚ)) : ApproxColor G (2 * ε + 1 / (L : ℚ)) := by
        have hc := approx_restore_of_rate hε p hp k
          ((p v - p u - (2 * (k : ℚ) + 1)) / ((J.dist u v : ℚ) + 1))
          (by change _ = _ * ((J.dist u v : ℚ) + 1)
              rw [div_mul_cancel₀ _ hD.ne'])
        apply hc.mono
        rw [abs_div, abs_of_pos hD]
        linarith
      by_cases heven : Even (J.dist u v)
      · have hlength : ((w.mapLe (G.deleteEdges_le {s(u, v)})).concat hadj.symm).length =
            J.dist u v + 1 := by
          rw [Walk.length_concat, Walk.length_mapLe, hw]
        have hlong : L < J.dist u v + 1 := by
          by_contra hn
          have hc := hshort u ((w.mapLe (G.deleteEdges_le {s(u, v)})).concat hadj.symm)
            (by rw [hlength]; exact le_of_not_gt hn)
          rw [hlength] at hc
          exact (Nat.even_add_one.mp hc) heven
        have hLD : (L : ℚ) ≤ (J.dist u v : ℚ) + 1 := by
          exact_mod_cast (Nat.le_of_lt hlong)
        obtain ⟨k, hk⟩ := rat_exists_odd_near (p v - p u)
        apply restore k
        calc
          |p v - p u - (2 * (k : ℚ) + 1)| / ((J.dist u v : ℚ) + 1) ≤
              1 / ((J.dist u v : ℚ) + 1) := div_le_div_of_nonneg_right hk hD.le
          _ ≤ 1 / (L : ℚ) := one_div_le_one_div_of_le hLq hLD
          _ ≤ ε + 1 / (L : ℚ) := le_add_of_nonneg_left hε
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
        obtain ⟨z, hz⟩ := approxLabel_walk hp w
        rw [hw] at hz
        have hid : 2 * ((z + (m : ℤ) : ℤ) : ℚ) + 1 =
            2 * (z : ℚ) + (J.dist u v : ℚ) := by
          rw [hm]
          push_cast
          ring
        apply restore (z + (m : ℤ))
        rw [hid]
        calc
          |p v - p u - (2 * (z : ℚ) + (J.dist u v : ℚ))| /
              ((J.dist u v : ℚ) + 1) ≤ ε :=
            (div_le_iff₀ hD).mpr (by nlinarith only [hz, hε])
          _ ≤ ε + 1 / (L : ℚ) := le_add_of_nonneg_right hinv
    · exact (approx_restore_unreachable hε u v hr h).mono hεδ
  · have hdel : G.deleteEdges {s(u, v)} = G := by
      apply deleteEdges_eq_self.mpr
      simpa only [Set.disjoint_singleton_right, mem_edgeSet] using hadj
    exact (hdel ▸ h).mono hεδ

end Erdos74Proof
