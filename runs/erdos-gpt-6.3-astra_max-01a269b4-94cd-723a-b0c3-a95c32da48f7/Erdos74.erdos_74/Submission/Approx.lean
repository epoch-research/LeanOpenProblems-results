import Submission.Local
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Restoring an edge in an approximate bicoloring

Use integer labels, thought of modulo `2*m`. Adjacent vertices should have nearly
antipodal labels. To restore an edge we first divide the labels by a large factor,
leaving room to change the differences on old edges by one unit. When the ends are
far apart this lets us turn one end to exactly the right position, tapering the
change to zero with graph distance. When they are close, local bipartiteness implies
that a short walk between them is odd, so division alone suffices.
-/

open SimpleGraph

namespace Erdos74

variable {V : Type*} {G H : SimpleGraph V} {x y u v : V} {m : ℕ}

/-- `a` and `b` are antipodal modulo `2*m`, up to error `err`. -/
def Across (m : ℕ) (a b err : ℤ) : Prop :=
  ∃ k : ℤ, |a - b - (2 * k + 1) * m| ≤ err

/-- A labeling with error at most two on each edge. -/
def Approx (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ c : V → ℤ, ∀ ⦃x y : V⦄, G.Adj x y → Across m (c x) (c y) 2

theorem Across.symm {a b t : ℤ} (h : Across m a b t) : Across m b a t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k - 1, ?_⟩
  rw [abs_le] at hk ⊢
  constructor <;> linarith

theorem Across.mono {a b t s : ℤ} (h : Across m a b t) (ht : t ≤ s) : Across m a b s := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans ht⟩

private theorem Across.shift {a b d e : ℤ} (h : Across m a b 1) (hd : |d - e| ≤ 1) :
    Across m (a + d) (b + e) 2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [abs_le] at hk hd ⊢
  omega

/-- A genuine bicoloring works at any scale. -/
theorem approx_of_bicoloring (c : V → Fin 2) (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) :
    Approx G m := by
  refine ⟨fun x => (c x).val * (m : ℤ), ?_⟩
  intro x y hxy
  have := hc hxy
  rcases (show ((c x).val = 0 ∧ (c y).val = 1) ∨ ((c x).val = 1 ∧ (c y).val = 0)
      from by omega) with h | h
  · exact ⟨-1, by simp [h.1, h.2]⟩
  · exact ⟨0, by simp [h.1, h.2]⟩

/-- At scale six, each of the three blocks of four residues is an independent color. -/
def third (z : ℤ) : Fin 3 := ⟨(z / 4 % 3).toNat, by omega⟩

theorem Across.third_ne {a b : ℤ} (h : Across 6 a b 2) : third a ≠ third b := by
  obtain ⟨k, hk⟩ := h
  rw [abs_le] at hk
  intro he
  have := congrArg Fin.val he
  dsimp [third] at this
  omega

/-! ## Division of labels -/

def factor (m : ℕ) : ℕ := 4 * m + 2

def upscale (m : ℕ) : ℕ := m * factor m

private theorem div_bound {a b z q : ℤ} (hq : 0 < q) (h : |a - b - z * q| ≤ q) :
    |a / q - b / q - z| ≤ 1 := by
  have upper (x y w : ℤ) (hw : x - y - w * q ≤ q) : x / q - y / q - w ≤ 1 := by
    have he := Int.ediv_le_ediv hq (show x ≤ y + (w + 1) * q by linarith)
    rw [Int.add_mul_ediv_right _ _ hq.ne'] at he
    omega
  rw [abs_le] at h ⊢
  have hl := upper b a (-z) (by linarith)
  exact ⟨by omega, upper a b z h.2⟩

private theorem Across.compress {a b : ℤ} (h : Across (upscale m) a b (factor m)) :
    Across m (a / factor m) (b / factor m) 1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, div_bound (by unfold factor; omega) ?_⟩
  simpa only [upscale, Nat.cast_mul, mul_assoc] using hk

theorem Approx.compress (h : Approx G (upscale m)) : Approx G m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => c x / factor m, ?_⟩
  intro x y hxy
  have hf : (2 : ℤ) ≤ factor m := by unfold factor; omega
  exact ((hc hxy).mono hf).compress.mono (by decide)

/-! ## Close endpoints -/

private theorem odd_walk_iff (p : H.Walk x y) (d : V → Fin 2)
    (hd : ∀ ⦃a b⦄, a ∈ p.support → b ∈ p.support → H.Adj a b → d a ≠ d b) :
    Odd p.length ↔ d x ≠ d y := by
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    simp only [Walk.support_cons, List.mem_cons] at hd
    have hx := hd (Or.inl rfl) (Or.inr p.start_mem_support) hxz
    have hi := ih (fun {_ _} ha hb => hd (Or.inr ha) (Or.inr hb))
    rw [Walk.length_cons, Nat.odd_add_one, hi]
    omega

private theorem LocallyBip.odd_walk {r : ℕ} (hl : LocallyBip G (r + 1))
    (hHG : H ≤ G) (hxy : G.Adj x y) (p : H.Walk x y) (hp : p.length ≤ r) : Odd p.length := by
  classical
  have hcard : p.support.toFinset.card ≤ r + 1 := by
    refine (List.toFinset_card_le _).trans ?_
    rw [Walk.length_support]
    exact Nat.succ_le_succ hp
  obtain ⟨d, hd⟩ := hl _ hcard
  have hd' := odd_walk_iff p d (fun {_ _} ha hb hab =>
    hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) (hHG hab))
  exact hd'.mpr (hd (List.mem_toFinset.mpr p.start_mem_support)
    (List.mem_toFinset.mpr p.end_mem_support) hxy)

/-- Errors add along a walk, and the parity of the multiple of `m` is its length parity. -/
private theorem walk_bound {c : V → ℤ}
    (hc : ∀ ⦃x y⦄, H.Adj x y → Across m (c x) (c y) 2) (p : H.Walk x y) :
    ∃ k : ℤ, |c x - c y - (2 * k + p.length) * m| ≤ 2 * (p.length : ℤ) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons x z y hxz p ih =>
    obtain ⟨k, hk⟩ := hc hxz
    obtain ⟨l, hl⟩ := ih
    refine ⟨k + l, ?_⟩
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at hk hl ⊢
    constructor <;> linarith

private theorem across_of_odd_walk {c : V → ℤ}
    (hc : ∀ ⦃x y⦄, H.Adj x y → Across m (c x) (c y) 2)
    (p : H.Walk x y) (hp : Odd p.length) : Across m (c x) (c y) (2 * p.length) := by
  obtain ⟨k, hk⟩ := walk_bound hc p
  obtain ⟨l, hl⟩ := hp
  refine ⟨k + l, ?_⟩
  have he : (2 * k + p.length : ℤ) = 2 * (k + l) + 1 := by omega
  rwa [he] at hk

/-! ## Far endpoints -/

/-- An integer-valued bump centered at `u` with slope at most one along edges. -/
private noncomputable def bump (H : SimpleGraph V) (u : V) (d : ℤ) (x : V) : ℤ := by
  classical
  exact if H.Reachable u x then max 0 (d - H.dist u x) else 0

private theorem bump_adj (u : V) (d : ℤ) (hxy : H.Adj x y) :
    |bump H u d x - bump H u d y| ≤ 1 := by
  by_cases hx : H.Reachable u x
  · have hy := hx.trans hxy.reachable
    rw [bump, if_pos hx, bump, if_pos hy, abs_le]
    have hdist := hxy.diff_dist_adj (u := u)
    omega
  · have hy : ¬ H.Reachable u y := fun hy => hx (hy.trans hxy.symm.reachable)
    simp [bump, hx, hy]

private theorem bump_far {d : ℤ} (hd : d < 2 * m)
    (hfar : ¬ ∃ p : H.Walk u v, p.length ≤ 2 * m) : bump H u d v = 0 := by
  by_cases hv : H.Reachable u v
  · obtain ⟨p, hp⟩ := hv.exists_walk_length_eq_dist
    have hlen : ¬ p.length ≤ 2 * m := fun h => hfar ⟨p, h⟩
    rw [bump, if_pos hv]
    omega
  · simp [bump, hv]

private theorem rotate (hm : 0 < m) (f : V → ℤ)
    (hf : ∀ ⦃x y⦄, H.Adj x y → Across m (f x) (f y) 1)
    (hfar : ¬ ∃ p : H.Walk u v, p.length ≤ 2 * m) :
    ∃ c : V → ℤ, (∀ ⦃x y⦄, H.Adj x y → Across m (c x) (c y) 2) ∧ Across m (c u) (c v) 2 := by
  let a := (m : ℤ) - (f u - f v)
  let d := a % (2 * m)
  have hm' : (0 : ℤ) < 2 * m := by omega
  have hd : 0 ≤ d := Int.emod_nonneg _ hm'.ne'
  have hu : bump H u d u = d := by simp [bump, hd, Reachable.rfl]
  have hv : bump H u d v = 0 := bump_far (Int.emod_lt_of_pos _ hm') hfar
  refine ⟨fun x => f x + bump H u d x, fun {_ _} h => (hf h).shift (bump_adj u d h), ?_⟩
  refine ⟨-(a / (2 * m)), ?_⟩
  simp only [hu, hv, add_zero, abs_le]
  have he : d = a - 2 * m * (a / (2 * m)) := Int.emod_def _ _
  dsimp [a] at he ⊢
  constructor <;> linarith

/-! ## Restoration -/

private theorem extend_edge (hm : 0 < m) (hl : LocallyBip G (2 * m + 1))
    (huv : G.Adj u v) (hHG : H ≤ G) (h : Approx H (upscale m)) :
    ∃ c : V → ℤ, (∀ ⦃x y⦄, H.Adj x y → Across m (c x) (c y) 2) ∧ Across m (c u) (c v) 2 := by
  obtain ⟨c, hc⟩ := h
  let f (x : V) := c x / (factor m : ℤ)
  have hf : ∀ ⦃x y⦄, H.Adj x y → Across m (f x) (f y) 1 := by
    intro x y hxy
    exact Across.compress ((hc hxy).mono (by unfold factor; omega))
  by_cases hnear : ∃ p : H.Walk u v, p.length ≤ 2 * m
  · obtain ⟨p, hp⟩ := hnear
    have hodd := hl.odd_walk hHG huv p hp
    have hw := across_of_odd_walk hc p hodd
    have he : (2 * p.length : ℤ) ≤ factor m := by unfold factor; omega
    exact ⟨f, fun {_ _} hxy => (hf hxy).mono (by decide),
      (hw.mono he).compress.mono (by decide)⟩
  · exact rotate hm f hf hnear

/-- One deleted edge can be restored at the cost of a reduction in scale. -/
theorem restore_edge (hm : 0 < m) (hl : LocallyBip G (2 * m + 1)) (e : Sym2 V)
    (h : Approx (G.deleteEdges {e}) (upscale m)) : Approx G m := by
  revert h
  refine Sym2.ind ?_ e
  intro u v h
  by_cases huv : G.Adj u v
  · obtain ⟨c, hc, he⟩ := extend_edge hm hl huv (deleteEdges_le _) h
    refine ⟨c, ?_⟩
    intro x y hxy
    by_cases heq : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · exact he.symm
    · exact hc (deleteEdges_adj.mpr ⟨hxy, heq⟩)
  · have he : G.deleteEdges {s(u, v)} = G :=
      deleteEdges_eq_self.mpr (Set.disjoint_singleton_right.mpr huv)
    rw [he] at h
    exact h.compress

end Erdos74
