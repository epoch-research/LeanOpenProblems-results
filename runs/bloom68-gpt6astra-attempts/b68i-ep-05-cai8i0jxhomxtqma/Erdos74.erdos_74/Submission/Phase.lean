import Submission.Basic

/-!
# Real phases and edge restoration

Phases are represented by real lifts, with odd integers recording all winding.
The constructions below work without any finiteness assumption on the vertex type.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u} {G H : SimpleGraph V}

lemma hasPhase_zero_of_isBipartite (h : G.IsBipartite) : HasPhase G 0 := by
  obtain ⟨c⟩ := h
  refine ⟨fun x => (c x).val, ?_⟩
  intro x y hxy
  have hne := c.valid hxy
  have hx := (c x).isLt
  have hy := (c y).isLt
  have hval : (c x).val ≠ (c y).val := fun he => hne (Fin.ext he)
  rcases (show (c x).val = 0 ∧ (c y).val = 1 ∨
      (c x).val = 1 ∧ (c y).val = 0 by omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨-1, by norm_num, by simp [hx, hy]⟩
  · exact ⟨1, by norm_num, by simp [hx, hy]⟩

private lemma floor_three_halves_mod_ne {a b : ℝ} {m : ℤ}
    (hm : Odd m) (h : |a - b - (m : ℝ)| < 1 / 3) :
    ⌊(3 / 2 : ℝ) * a⌋ % 3 ≠ ⌊(3 / 2 : ℝ) * b⌋ % 3 := by
  obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hm
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  push_cast at hlo hhi
  have hlow : 3 * k < ⌊(3 / 2 : ℝ) * a⌋ - ⌊(3 / 2 : ℝ) * b⌋ := by
    have hreal : (3 : ℝ) * k <
        (⌊(3 / 2 : ℝ) * a⌋ : ℝ) - (⌊(3 / 2 : ℝ) * b⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one ((3 / 2 : ℝ) * a),
        Int.floor_le ((3 / 2 : ℝ) * b)]
    exact_mod_cast hreal
  have hupp : ⌊(3 / 2 : ℝ) * a⌋ - ⌊(3 / 2 : ℝ) * b⌋ < 3 * k + 3 := by
    have hreal : (⌊(3 / 2 : ℝ) * a⌋ : ℝ) - (⌊(3 / 2 : ℝ) * b⌋ : ℝ) <
        (3 : ℝ) * k + 3 := by
      linarith [Int.floor_le ((3 / 2 : ℝ) * a),
        Int.lt_floor_add_one ((3 / 2 : ℝ) * b)]
    exact_mod_cast hreal
  omega

lemma colorable_three_of_hasPhase {δ : ℝ} (hδ : δ < 1 / 3)
    (h : HasPhase G δ) : G.Colorable 3 := by
  obtain ⟨φ, hφ⟩ := h
  let C : G.Coloring (ZMod 3) := SimpleGraph.Coloring.mk
    (fun x => (⌊(3 / 2 : ℝ) * φ x⌋ : ZMod 3)) (by
      intro x y hxy heq
      obtain ⟨m, hm, he⟩ := hφ hxy
      have hmod := (ZMod.intCast_eq_intCast_iff' _ _ 3).mp heq
      exact floor_three_halves_mod_ne hm (he.trans_lt hδ) hmod)
  simpa only [ZMod.card] using C.colorable

/-- The integer lift of a path has the parity of its length, and its error is
at most the sum of the edge errors. In particular this also records winding. -/
lemma nearodd_sum {φ : V → ℝ} {δ : ℝ} (hφ : NearOdd H φ δ)
    {x y : V} (p : H.Walk x y) :
    ∃ m : ℤ, (Odd m ↔ Odd p.length) ∧
      |φ x - φ y - (m : ℝ)| ≤ (p.length : ℝ) * δ := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons x y z hxy p ih =>
    obtain ⟨m, hm, hem⟩ := hφ hxy
    obtain ⟨n, hn, hen⟩ := ih
    refine ⟨m + n, ?_, ?_⟩
    · simpa only [Walk.length_cons, Int.odd_add, hm, true_iff,
        ← Int.not_odd_iff_even, Nat.odd_add_one] using not_congr hn
    · calc
        |φ x - φ z - ((m + n : ℤ) : ℝ)| =
            |(φ x - φ y - (m : ℝ)) + (φ y - φ z - (n : ℝ))| := by
          congr 1
          push_cast
          ring
        _ ≤ |φ x - φ y - (m : ℝ)| + |φ y - φ z - (n : ℝ)| := abs_add_le _ _
        _ ≤ δ + (p.length : ℝ) * δ := add_le_add hem hen
        _ = ((Walk.cons hxy p).length : ℝ) * δ := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring

private lemma reachable_iff_of_adj (u : V) {x y : V} (hxy : H.Adj x y) :
    H.Reachable u x ↔ H.Reachable u y :=
  ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩

private lemma abs_dist_sub_dist_le_one (u : V) {x y : V} (hxy : H.Adj x y) :
    |(H.dist u x : ℝ) - (H.dist u y : ℝ)| ≤ 1 := by
  have h₁ := hxy.reachable.dist_triangle_right u
  have h₂ := hxy.symm.reachable.dist_triangle_right u
  rw [dist_eq_one_iff_adj.mpr hxy] at h₁
  rw [dist_eq_one_iff_adj.mpr hxy.symm] at h₂
  have h₁' : (H.dist u y : ℝ) ≤ (H.dist u x : ℝ) + 1 := by exact_mod_cast h₁
  have h₂' : (H.dist u x : ℝ) ≤ (H.dist u y : ℝ) + 1 := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_cycle_succ_dist {u v : V} (hHG : H ≤ G) (huv : G.Adj u v)
    (hr : H.Reachable u v) (hn : ¬ H.Adj u v) :
    ∃ w : G.Walk v v, w.IsCycle ∧ w.length = H.dist u v + 1 := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  have hd := hr.one_lt_dist_of_ne_of_not_adj huv.ne hn
  refine ⟨Walk.cons huv.symm (p.mapLe hHG), ?_, by simp [hlen]⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · simpa using Walk.IsPath.mapLe hHG hp
  · simp only [Walk.length_cons, Walk.length_mapLe, hlen]
    omega

private lemma taper_difference (a b d : ℝ) (hd : 0 < d)
    (hab : |a - b| ≤ 1) :
    |max 0 (1 - a / d) - max 0 (1 - b / d)| ≤ 1 / d := by
  calc
    |max 0 (1 - a / d) - max 0 (1 - b / d)| ≤
        |(1 - a / d) - (1 - b / d)| := by
      simpa only [max_comm (1 - a / d) 0, max_comm (1 - b / d) 0] using
        abs_max_sub_max_le_abs (1 - a / d) (1 - b / d) 0
    _ = |a - b| / d := by
      rw [show (1 - a / d) - (1 - b / d) = -(a - b) / d by ring]
      rw [abs_div, abs_neg, abs_of_pos hd]
    _ ≤ 1 / d := div_le_div_of_nonneg_right hab hd.le

/-- Every real number lies within one unit of an odd integer. -/
private lemma exists_odd_sub_le_one (a : ℝ) :
    ∃ m : ℤ, Odd m ∧ |a - (m : ℝ)| ≤ 1 := by
  let k : ℤ := round ((a - 1) / 2)
  refine ⟨2 * k + 1, odd_iff_exists_bit1.mpr ⟨k, rfl⟩, ?_⟩
  have hk := abs_sub_round ((a - 1) / 2)
  change |(a - 1) / 2 - (k : ℝ)| ≤ 1 / 2 at hk
  have heq : a - ((2 * k + 1 : ℤ) : ℝ) =
      2 * ((a - 1) / 2 - (k : ℝ)) := by push_cast; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Adding a real perturbation costs no more than its edgewise oscillation. -/
private lemma nearOdd_add {φ f : V → ℝ} {δ ε : ℝ}
    (hφ : NearOdd H φ δ)
    (hf : ∀ ⦃x y⦄, H.Adj x y → |f x - f y| ≤ ε) :
    NearOdd H (fun x => φ x + f x) (δ + ε) := by
  intro x y hxy
  obtain ⟨m, hm, he⟩ := hφ hxy
  refine ⟨m, hm, ?_⟩
  calc
    |(φ x + f x) - (φ y + f y) - (m : ℝ)| =
        |(φ x - φ y - (m : ℝ)) + (f x - f y)| := by congr 1; ring
    _ ≤ |φ x - φ y - (m : ℝ)| + |f x - f y| := abs_add_le _ _
    _ ≤ δ + ε := add_le_add he (hf hxy)

private lemma nearOdd_restore_singleton {ψ : V → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (u v : V)
    (hψ : NearOdd (G.deleteEdges {s(u, v)}) ψ ε)
    (m : ℤ) (hm : Odd m) (huv : ψ u - ψ v = (m : ℝ)) :
    NearOdd G ψ ε := by
  intro x y hxy
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨m, hm, by simpa [huv] using hε⟩
    · refine ⟨-m, hm.neg, ?_⟩
      have heq : ψ x - ψ y - ((-m : ℤ) : ℝ) = 0 := by
        push_cast
        linarith
      rw [heq, abs_zero]
      exact hε
  · exact hψ (deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩)

private lemma hasPhase_restore_singleton_of_profile {φ : V → ℝ} {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (u v : V)
    (hφ : NearOdd (G.deleteEdges {s(u, v)}) φ δ)
    (f : V → ℝ) (hfu : f u = 1) (hfv : f v = 0)
    (m : ℤ) (hm : Odd m)
    (hf : ∀ ⦃x y⦄, (G.deleteEdges {s(u, v)}).Adj x y →
      |(φ v - φ u + (m : ℝ)) * (f x - f y)| ≤ ε) :
    HasPhase G (δ + ε) := by
  let ψ : V → ℝ := fun x => φ x + (φ v - φ u + (m : ℝ)) * f x
  refine ⟨ψ, nearOdd_restore_singleton (add_nonneg hδ hε) u v ?_ m hm ?_⟩
  · apply nearOdd_add hφ
    intro x y hxy
    simpa only [← mul_sub] using hf hxy
  · dsimp [ψ]
    rw [hfu, hfv]
    ring

private lemma exists_phase_taper {u v : V} (hr : H.Reachable u v) (hne : u ≠ v) :
    ∃ f : V → ℝ, f u = 1 ∧ f v = 0 ∧
      ∀ ⦃x y⦄, H.Adj x y → |f x - f y| ≤ 1 / (H.dist u v : ℝ) := by
  classical
  have hd : (0 : ℝ) < H.dist u v := by exact_mod_cast hr.pos_dist_of_ne hne
  let f : V → ℝ := fun x =>
    if H.Reachable u x then max 0 (1 - (H.dist u x : ℝ) / (H.dist u v : ℝ)) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [f]
  · simp [f, hr, ne_of_gt hd]
  · intro x y hxy
    by_cases hx : H.Reachable u x
    · have hy := (reachable_iff_of_adj u hxy).mp hx
      simp only [f, if_pos hx, if_pos hy]
      exact taper_difference _ _ _ hd (abs_dist_sub_dist_le_one u hxy)
    · have hy : ¬ H.Reachable u y := fun hy => hx ((reachable_iff_of_adj u hxy).mpr hy)
      simp only [f, if_neg hx, if_neg hy, sub_self, abs_zero]
      positivity

/-- Restore one deleted edge. Odd shortest paths control the shift by accumulated
phase error; even shortest paths give a long odd cycle and hence a small taper slope. -/
lemma hasPhase_restore_singleton {A : ℕ} (hA : 0 < A)
    (hg : NoShortOddCycles G A) {δ : ℝ} (hδ : 0 ≤ δ) (u v : V)
    (h : HasPhase (G.deleteEdges {s(u, v)}) δ) :
    HasPhase G (2 * δ + 1 / (A : ℝ)) := by
  classical
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hi : (0 : ℝ) ≤ 1 / (A : ℝ) := by positivity
  have hε : 0 ≤ δ + 1 / (A : ℝ) := add_nonneg hδ hi
  by_cases huv : G.Adj u v
  · obtain ⟨φ, hφ⟩ := h
    let H := G.deleteEdges {s(u, v)}
    have hHG : H ≤ G := G.deleteEdges_le _
    have hn : ¬ H.Adj u v := by simp [H]
    suffices HasPhase G (δ + (δ + 1 / (A : ℝ))) by
      convert this using 1
      ring
    by_cases hr : H.Reachable u v
    · have hd : (0 : ℝ) < H.dist u v := by exact_mod_cast hr.pos_dist_of_ne huv.ne
      obtain ⟨f, hfu, hfv, hf⟩ := exists_phase_taper hr huv.ne
      obtain ⟨m, hm, he⟩ : ∃ m : ℤ, Odd m ∧
          |φ u - φ v - (m : ℝ)| / (H.dist u v : ℝ) ≤ δ + 1 / (A : ℝ) := by
        by_cases ho : Odd (H.dist u v)
        · obtain ⟨p, _, hlen⟩ := hr.exists_path_of_dist
          obtain ⟨m, hm, he⟩ := nearodd_sum hφ p
          refine ⟨m, hm.mpr (by simpa only [hlen] using ho), ?_⟩
          rw [hlen] at he
          have hdiv : |φ u - φ v - (m : ℝ)| / (H.dist u v : ℝ) ≤ δ :=
            (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using he)
          exact hdiv.trans (le_add_of_nonneg_right hi)
        · have heven : Even (H.dist u v) := Nat.not_odd_iff_even.mp ho
          obtain ⟨w, hw, hlen⟩ := exists_cycle_succ_dist hHG huv hr hn
          have how : Odd w.length := by rw [hlen]; exact heven.add_odd odd_one
          have hAd : A ≤ H.dist u v := by
            have hcycle := hg w hw how
            omega
          obtain ⟨m, hm, he⟩ := exists_odd_sub_le_one (φ u - φ v)
          refine ⟨m, hm, ?_⟩
          calc
            |φ u - φ v - (m : ℝ)| / (H.dist u v : ℝ) ≤
                1 / (H.dist u v : ℝ) := div_le_div_of_nonneg_right he hd.le
            _ ≤ 1 / (A : ℝ) :=
              one_div_le_one_div_of_le hA' (by exact_mod_cast hAd)
            _ ≤ δ + 1 / (A : ℝ) := le_add_of_nonneg_left hδ
      apply hasPhase_restore_singleton_of_profile hδ hε u v hφ f hfu hfv m hm
      intro x y hxy
      calc
        |(φ v - φ u + (m : ℝ)) * (f x - f y)| =
            |φ u - φ v - (m : ℝ)| * |f x - f y| := by
          rw [abs_mul, show φ v - φ u + (m : ℝ) = -(φ u - φ v - (m : ℝ)) by ring,
            abs_neg]
        _ ≤ |φ u - φ v - (m : ℝ)| * (1 / (H.dist u v : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf hxy) (abs_nonneg _)
        _ = |φ u - φ v - (m : ℝ)| / (H.dist u v : ℝ) := by ring
        _ ≤ δ + 1 / (A : ℝ) := he
    · let f : V → ℝ := fun x => if H.Reachable u x then 1 else 0
      apply hasPhase_restore_singleton_of_profile hδ hε u v hφ f
        (by simp [f]) (by simp [f, hr]) 1 odd_one
      intro x y hxy
      have hff : f x = f y := by
        dsimp [f]
        rw [reachable_iff_of_adj u hxy]
      rw [hff, sub_self, mul_zero, abs_zero]
      exact hε
  · apply HasPhase.mono_error (δ := δ) ?_ (by linarith)
    apply h.mono
    intro x y hxy
    refine deleteEdges_adj.mpr ⟨hxy, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv hxy
    · exact huv hxy.symm

/-- Restore an arbitrary finite set of edges, with the exact iterated affine bound.
The set may also contain nonedges (or diagonal unordered pairs). -/
lemma hasPhase_restore {A : ℕ} (hA : 0 < A) (hg : NoShortOddCycles G A)
    (F : Finset (Sym2 V)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : HasPhase (G.deleteEdges (↑F : Set (Sym2 V))) δ) :
    HasPhase G ((2 : ℝ) ^ F.card * δ + ((2 : ℝ) ^ F.card - 1) / (A : ℝ)) := by
  classical
  induction F using Finset.induction_on generalizing G with
  | empty => simpa using h
  | @insert e F he ih =>
    have hdel : HasPhase ((G.deleteEdges {e}).deleteEdges (↑F : Set (Sym2 V))) δ := by
      simpa only [deleteEdges_deleteEdges, Finset.coe_insert, Set.singleton_union] using h
    have hp := ih (G := G.deleteEdges {e}) (hg.mono (G.deleteEdges_le _)) hdel
    have hnonneg : 0 ≤ (2 : ℝ) ^ F.card * δ + ((2 : ℝ) ^ F.card - 1) / (A : ℝ) :=
      add_nonneg (mul_nonneg (by positivity) hδ)
        (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Nat.cast_nonneg _))
    have hrest : HasPhase G
        (2 * ((2 : ℝ) ^ F.card * δ + ((2 : ℝ) ^ F.card - 1) / (A : ℝ)) +
          1 / (A : ℝ)) := by
      induction e using Sym2.inductionOn with
      | _ u v => exact hasPhase_restore_singleton hA hg hnonneg u v hp
    convert hrest using 1
    rw [Finset.card_insert_of_notMem he, pow_succ]
    ring

end Erdos74Proof
