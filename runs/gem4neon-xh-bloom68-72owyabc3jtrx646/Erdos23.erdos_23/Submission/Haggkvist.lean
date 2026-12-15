import Submission.WeightedGraph

open SimpleGraph BigOperators Finset

namespace Erdos23

section OddWalks

variable {V : Type*}

/-- Reachability by a walk of given parity (`false` = even, `true` = odd). -/
inductive ReachParity (G : SimpleGraph V) : V → V → Bool → Prop where
  | refl (u : V) : ReachParity G u u false
  | step {u v w : V} {b : Bool} : ReachParity G u v b → G.Adj v w → ReachParity G u w (!b)

lemma ReachParity.symm {G : SimpleGraph V} {u v : V} {b : Bool}
    (h : ReachParity G u v b) : ReachParity G v u b := by
  have prepend : ∀ {a x y : V} {c : Bool}, G.Adj a x → ReachParity G x y c →
      ReachParity G a y (!c) := by
    intro a x y c hax hxy
    induction hxy with
    | refl => exact ReachParity.step (ReachParity.refl a) hax
    | step _ hst ih2 =>
      have h1 := ReachParity.step ih2 hst
      simpa using h1
  induction h with
  | refl => exact ReachParity.refl _
  | step _ hadj ih => exact prepend hadj.symm ih

lemma ReachParity.trans {G : SimpleGraph V} {u v w : V} {b₁ b₂ : Bool}
    (h₁ : ReachParity G u v b₁) (h₂ : ReachParity G v w b₂) :
    ReachParity G u w (xor b₁ b₂) := by
  induction h₂ with
  | refl => simpa using h₁
  | @step _ _ b' _ hxy ih =>
    have h := ReachParity.step ih hxy
    cases b₁ <;> cases b' <;> simpa using h

/-- A closed walk of length `m` in `G`, indexed by `Fin m`. -/
def IsClosedWalk (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) (c : Fin m → V) : Prop :=
  ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)

/-- A walk of length `k` from `u` to `v` indexed by `Fin (k + 1)`. -/
def IsWalkOfLen (G : SimpleGraph V) (k : ℕ) (u v : V) (p : Fin (k + 1) → V) : Prop :=
  p ⟨0, Nat.zero_lt_succ k⟩ = u ∧ p ⟨k, Nat.lt_succ_self k⟩ = v ∧
  ∀ i : Fin k, G.Adj (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

lemma reachParity_implies_walk {G : SimpleGraph V} {u v : V} {b : Bool}
    (h : ReachParity G u v b) :
    ∃ k : ℕ, (decide (Odd k) = b) ∧ ∃ p : Fin (k + 1) → V, IsWalkOfLen G k u v p := by
  induction h with
  | refl =>
    refine ⟨0, by decide, fun _ => _, rfl, rfl, fun i => (Nat.not_lt_zero i.val i.isLt).elim⟩
  | @step _ w _ _ hvw ih =>
    rcases ih with ⟨k, hk, p, hp0, hpk, hpadj⟩
    refine ⟨k + 1, ?_, fun i => if h : i.val ≤ k then p ⟨i.val, Nat.lt_succ_of_le h⟩ else w, ?_, ?_, ?_⟩
    · rw [← hk]
      cases hodd : decide (Odd k)
      · have hne : ¬ Odd k := of_decide_eq_false hodd
        rw [Nat.not_odd_iff_even] at hne
        exact decide_eq_true (hne.add_one)
      · have ho : Odd k := of_decide_eq_true hodd
        have hne : ¬ Odd (k + 1) := by
          rw [Nat.not_odd_iff_even]
          exact ho.add_one
        exact decide_eq_false hne
    · simp; exact hp0
    · simp
    · intro i
      by_cases hi : i.val < k
      · have h1 : i.val ≤ k := le_of_lt hi
        have h2 : i.val + 1 ≤ k := hi
        simp only [h1, h2, ↓reduceDIte]
        exact hpadj ⟨i.val, hi⟩
      · have heq : i.val = k := by omega
        have h1 : i.val ≤ k := le_of_eq heq
        have h2 : ¬ (i.val + 1 ≤ k) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have : p ⟨i.val, Nat.lt_succ_of_le h1⟩ = p ⟨k, Nat.lt_succ_self k⟩ := by congr 1; exact Fin.ext heq
        rw [this, hpk]
        exact hvw

lemma walk_closed_of_odd_self_reach {G : SimpleGraph V} {u : V}
    (h : ReachParity G u u true) :
    ∃ m : ℕ, ∃ hm : 0 < m, Odd m ∧ ∃ c : Fin m → V, IsClosedWalk G hm c := by
  rcases reachParity_implies_walk h with ⟨k, hk, p, hp0, hpk, hpadj⟩
  have hodd : Odd k := of_decide_eq_true hk
  have hkpos : 0 < k := by
    rcases hodd with ⟨t, rfl⟩; omega
  refine ⟨k, hkpos, hodd, fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
  intro i
  by_cases hi : i.val + 1 < k
  · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
    have hstep := hpadj i
    have hfin : (⟨(i.val + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = ⟨i.val + 1, hi⟩ := Fin.ext hmod
    simpa [hmod] using hstep
  · have heq : i.val + 1 = k := by omega
    have hmod : (i.val + 1) % k = 0 := by rw [heq, Nat.mod_self]
    have hstep := hpadj i
    have hfin1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
    rw [hfin1, hpk, ← hp0] at hstep
    simpa [hmod] using hstep

/-- If `G` has no closed odd walk, then `G` admits a proper 2-coloring `V → Bool`. -/
lemma exists_two_coloring_of_no_odd_walk (G : SimpleGraph V)
    (hno : ∀ u : V, ¬ ReachParity G u u true) :
    ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  -- Equivalence relation: reachable in some parity
  let R : V → V → Prop := fun u v => ∃ b, ReachParity G u v b
  have hR_refl : ∀ u, R u u := fun u => ⟨false, ReachParity.refl u⟩
  have hR_symm : ∀ {u v}, R u v → R v u := fun ⟨b, h⟩ => ⟨b, h.symm⟩
  have hR_trans : ∀ {u v w}, R u v → R v w → R u w :=
    fun ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨xor b1 b2, h1.trans h2⟩
  let setoid : Setoid V := ⟨R, ⟨hR_refl, @hR_symm, @hR_trans⟩⟩
  let rep : V → V := fun v => Quotient.out (Quotient.mk setoid v)
  have hrep_eq : ∀ {u v}, R u v → rep u = rep v := by
    intro u v huv
    dsimp [rep]
    congr 1
    exact Quotient.sound huv
  have hrep_reach : ∀ v, R (rep v) v := by
    intro v
    have hq : Quotient.mk setoid (rep v) = Quotient.mk setoid v := Quotient.out_eq _
    exact Quotient.exact hq
  let f : V → Bool := fun v => Classical.choose (hrep_reach v)
  have hf : ∀ v, ReachParity G (rep v) v (f v) := fun v => Classical.choose_spec (hrep_reach v)
  refine ⟨f, fun u v huv => ?_⟩
  have hRuv : R u v := ⟨true, ReachParity.step (ReachParity.refl u) huv⟩
  have hreq : rep u = rep v := hrep_eq hRuv
  intro hfeq
  have h1 : ReachParity G (rep u) v (!f u) := ReachParity.step (hf u) huv
  have h2 : ReachParity G v (rep u) (f u) := by
    rw [hreq, hfeq]; exact (hf v).symm
  have h3 := h1.trans h2
  have hxor : xor (!f u) (f u) = true := by cases f u <;> decide
  rw [hxor] at h3
  exact hno (rep u) h3

/-- If `G` has no proper 2-coloring, then there is a shortest closed odd walk. -/
lemma exists_min_odd_closed_walk (G : SimpleGraph V)
    (hnb : ¬ ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v) :
    ∃ (m : ℕ) (hm : 0 < m) (c : Fin m → V),
      Odd m ∧ IsClosedWalk G hm c ∧
      ∀ (m' : ℕ) (hm' : 0 < m'), Odd m' → m' < m → ¬ ∃ c' : Fin m' → V, IsClosedWalk G hm' c' := by
  classical
  have hex_u : ∃ u, ReachParity G u u true := by
    by_contra h
    push Not at h
    exact hnb (exists_two_coloring_of_no_odd_walk G h)
  rcases hex_u with ⟨u, hu⟩
  have hex_m : ∃ m : ℕ, ∃ hm : 0 < m, Odd m ∧ ∃ c : Fin m → V, IsClosedWalk G hm c :=
    walk_closed_of_odd_self_reach hu
  let m := Nat.find hex_m
  have hm_spec := Nat.find_spec hex_m
  rcases hm_spec with ⟨hm_pos, hodd, c, hc⟩
  refine ⟨m, hm_pos, c, hodd, hc, fun m' hm' hodd' hlt ⟨c', hc'⟩ => ?_⟩
  exact Nat.find_min hex_m hlt ⟨hm', hodd', c', hc'⟩

open scoped Classical in
/-- In a triangle-free graph, every vertex has at most 2 neighbors on a shortest closed odd walk. -/
lemma min_odd_walk_card_neighbors_le_two {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {m : ℕ} {hm : 0 < m} {c : Fin m → V} (hodd : Odd m) (hc : IsClosedWalk G hm c)
    (hmin : ∀ (m' : ℕ) (hm' : 0 < m'), Odd m' → m' < m → ¬ ∃ c' : Fin m' → V, IsClosedWalk G hm' c')
    (u : V) :
    (Finset.univ.filter fun i : Fin m => G.Adj (c i) u).card ≤ 2 := by
  rw [cliqueFree_three_iff] at hcf
  -- Helper: build a closed walk from u along arc [a, a + d] (mod m) of length d + 2
  have arc_walk : ∀ (a d : ℕ), 1 ≤ d → d < m →
      G.Adj (c ⟨a % m, Nat.mod_lt _ hm⟩) u →
      G.Adj (c ⟨(a + d) % m, Nat.mod_lt _ hm⟩) u →
      ∃ c' : Fin (d + 2) → V, IsClosedWalk G (by omega) c' := by
    intro a d hd1 hdm ha had
    let c' : Fin (d + 2) → V := fun t =>
      if t.val ≤ d then c ⟨(a + t.val) % m, Nat.mod_lt _ hm⟩ else u
    refine ⟨c', fun t => ?_⟩
    by_cases ht1 : t.val < d
    · have hle1 : t.val ≤ d := le_of_lt ht1
      have hle2 : t.val + 1 ≤ d := ht1
      have hmod : (t.val + 1) % (d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [c', hle1, hmod, hle2, ↓reduceIte]
      have hstep := hc ⟨(a + t.val) % m, Nat.mod_lt _ hm⟩
      have hmod2 : ((a + t.val) % m + 1) % m = (a + (t.val + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [hmod2] using hstep
    · by_cases ht2 : t.val = d
      · have hmod : (t.val + 1) % (d + 2) = d + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have hle1 : t.val ≤ d := le_of_eq ht2
        have hnle : ¬ ((t.val + 1) % (d + 2) ≤ d) := by omega
        simp only [c', hle1, hnle, ↓reduceIte]
        have hfin : (⟨(a + t.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(a + d) % m, Nat.mod_lt _ hm⟩ :=
          Fin.ext (by rw [ht2])
        rw [hfin]
        exact had
      · have ht3 : t.val = d + 1 := by omega
        have hnle : ¬ (t.val ≤ d) := by omega
        have hmod : (t.val + 1) % (d + 2) = 0 := by rw [ht3]; exact Nat.mod_self (d + 2)
        have hle0 : (t.val + 1) % (d + 2) ≤ d := by omega
        simp only [c', hnle, hle0, ↓reduceIte]
        have hfin : (⟨(a + (t.val + 1) % (d + 2)) % m, Nat.mod_lt _ hm⟩ : Fin m) =
            ⟨a % m, Nat.mod_lt _ hm⟩ := Fin.ext (by rw [hmod, Nat.add_zero])
        rw [hfin]
        exact ha.symm
  -- No two adjacent indices can both be neighbors of u (triangle-free)
  have no_consec : ∀ (a : ℕ),
      ¬ (G.Adj (c ⟨a % m, Nat.mod_lt _ hm⟩) u ∧ G.Adj (c ⟨(a + 1) % m, Nat.mod_lt _ hm⟩) u) := by
    intro a ⟨h1, h2⟩
    have hstep := hc ⟨a % m, Nat.mod_lt _ hm⟩
    have hmod2 : ((a % m) + 1) % m = (a + 1) % m := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show (⟨((a % m) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(a + 1) % m, Nat.mod_lt _ hm⟩ from Fin.ext hmod2] at hstep
    exact hcf _ _ _ hstep h2 h1
  by_contra hgt
  push Not at hgt
  -- Extract 3 distinct elements i1 < i2 < i3 in the neighbor filter
  let S := Finset.univ.filter fun i : Fin m => G.Adj (c i) u
  have h3 : 3 ≤ S.card := hgt
  rcases Finset.exists_subset_card_eq h3 with ⟨T, hTS, hTcard⟩
  rw [Finset.card_eq_three] at hTcard
  rcases hTcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hx : G.Adj (c x) u := (Finset.mem_filter.mp (hTS (by simp))).2
  have hy : G.Adj (c y) u := (Finset.mem_filter.mp (hTS (by simp))).2
  have hz : G.Adj (c z) u := (Finset.mem_filter.mp (hTS (by simp))).2
  -- Sort x, y, z by their Fin values into i < j < l
  have hsorted : ∃ i j l : Fin m, i.val < j.val ∧ j.val < l.val ∧
      G.Adj (c i) u ∧ G.Adj (c j) u ∧ G.Adj (c l) u := by
    have hne1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hne2 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    have hne3 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · rcases lt_or_gt_of_ne hne3 with h2 | h2
      · exact ⟨x, y, z, h1, h2, hx, hy, hz⟩
      · rcases lt_or_gt_of_ne hne2 with h3 | h3
        · exact ⟨x, z, y, h3, h2, hx, hz, hy⟩
        · exact ⟨z, x, y, h3, h1, hz, hx, hy⟩
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · exact ⟨y, x, z, h1, h2, hy, hx, hz⟩
      · rcases lt_or_gt_of_ne hne3 with h3 | h3
        · exact ⟨y, z, x, h3, h2, hy, hz, hx⟩
        · exact ⟨z, y, x, h3, h1, hz, hy, hx⟩
  rcases hsorted with ⟨i, j, l, hij, hjl, hi, hj, hl⟩
  let d1 := j.val - i.val
  let d2 := l.val - j.val
  let d3 := m - (l.val - i.val)
  have hd_sum : d1 + d2 + d3 = m := by omega
  -- Check each arc has length >= 2 (otherwise consecutive vertices both adj to u)
  have hd1_ge2 : 2 ≤ d1 := by
    by_contra hlt
    have h1 : j.val = i.val + 1 := by omega
    apply no_consec i.val
    refine ⟨?_, ?_⟩
    · simpa [Nat.mod_eq_of_lt i.isLt] using hi
    · rw [← h1]; simpa [Nat.mod_eq_of_lt j.isLt] using hj
  have hd2_ge2 : 2 ≤ d2 := by
    by_contra hlt
    have h1 : l.val = j.val + 1 := by omega
    apply no_consec j.val
    refine ⟨?_, ?_⟩
    · simpa [Nat.mod_eq_of_lt j.isLt] using hj
    · rw [← h1]; simpa [Nat.mod_eq_of_lt l.isLt] using hl
  have hd3_ge2 : 2 ≤ d3 := by
    by_contra hlt
    have h1 : l.val + 1 = i.val + m := by omega
    apply no_consec l.val
    refine ⟨?_, ?_⟩
    · simpa [Nat.mod_eq_of_lt l.isLt] using hl
    · have hmod : (l.val + 1) % m = i.val := by rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      simpa [hmod] using hi
  -- Since d1 + d2 + d3 = m is odd, at least one of d1, d2, d3 is odd
  have hone_odd : Odd d1 ∨ Odd d2 ∨ Odd d3 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    rw [Nat.not_odd_iff_even] at h1 h2 h3
    have hev : Even m := by rw [← hd_sum]; exact (h1.add h2).add h3
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  rcases hone_odd with ho1 | ho2 | ho3
  · have hwalk := arc_walk i.val d1 (by omega) (by omega)
      (by simpa [Nat.mod_eq_of_lt i.isLt] using hi)
      (by have : i.val + d1 = j.val := by omega
          rw [this]; simpa [Nat.mod_eq_of_lt j.isLt] using hj)
    have hodd' : Odd (d1 + 2) := by rcases ho1 with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    exact hmin (d1 + 2) (by omega) hodd' (by omega) hwalk
  · have hwalk := arc_walk j.val d2 (by omega) (by omega)
      (by simpa [Nat.mod_eq_of_lt j.isLt] using hj)
      (by have : j.val + d2 = l.val := by omega
          rw [this]; simpa [Nat.mod_eq_of_lt l.isLt] using hl)
    have hodd' : Odd (d2 + 2) := by rcases ho2 with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    exact hmin (d2 + 2) (by omega) hodd' (by omega) hwalk
  · have hwalk := arc_walk l.val d3 (by omega) (by omega)
      (by simpa [Nat.mod_eq_of_lt l.isLt] using hl)
      (by have : (l.val + d3) % m = i.val := by
            have hsum : l.val + d3 = i.val + m := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          simpa [this] using hi)
    have hodd' : Odd (d3 + 2) := by rcases ho3 with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    exact hmin (d3 + 2) (by omega) hodd' (by omega) hwalk

end OddWalks

section WeightedHaggkvist

variable {V : Type*} [Fintype V]

lemma zmod5_sum_shift (f : ZMod 5 → ℝ) (j : ZMod 5) :
    ∑ k : ZMod 5, f k = f j + f (j + 1) + f (j + 2) + f (j + 3) + f (j + 4) := by
  have hperm := Fintype.sum_equiv (Equiv.addLeft j) (fun k => f (j + k)) (fun k => f k) (fun _ => rfl)
  rw [← hperm]
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_zero]
  ring

/-- **Weighted Häggkvist Theorem**: every triangle-free graph with positive weighted minimum degree
`> 3/8` (normalized to total weight `1`) admits a homomorphism to `C₅`. -/
theorem weighted_haggkvist (G : SimpleGraph V) (w : V → ℝ)
    (hcf : G.CliqueFree 3)
    (hw : ∀ v, 0 ≤ w v)
    (htot : totalWeight w = 1)
    (hdeg : ∀ v, (3 / 8 : ℝ) < weightedDeg G w v) :
    ∃ φ : V → ZMod 5, ∀ u v, G.Adj u v → φ v = φ u + 1 ∨ φ v = φ u - 1 := by
  classical
  -- Case 0: G is bipartite
  by_cases hbip : ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v
  · rcases hbip with ⟨f, hf⟩
    refine ⟨fun v => if f v then 0 else 1, fun u v huv => ?_⟩
    have hne := hf u v huv
    cases hfu : f u <;> cases hfv : f v
    · exact (hne (by rw [hfu, hfv])).elim
    · right; simp [hfu, hfv]
    · left; simp [hfu, hfv]
    · exact (hne (by rw [hfu, hfv])).elim
  -- Case 1: G is not bipartite; take shortest closed odd walk
  rcases exists_min_odd_closed_walk G hbip with ⟨m, hm, c, hodd, hc, hmin⟩
  have hcf' := (cliqueFree_three_iff G).mp hcf
  -- m ≠ 1 (loopless) and m ≠ 3 (triangle-free)
  have hm_ge5 : 5 ≤ m := by
    have hm1 : m ≠ 1 := by
      intro h1; subst h1
      have h0 := hc ⟨0, by omega⟩
      simp at h0
    have hm3 : m ≠ 3 := by
      intro h3; subst h3
      have h0 := hc ⟨0, by omega⟩
      have h1 := hc ⟨1, by omega⟩
      have h2 := hc ⟨2, by omega⟩
      exact hcf' (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) h0 h1 (by simpa using h2.symm)
    rcases hodd with ⟨t, rfl⟩
    omega
  -- Double count ∑ i, weightedDeg (c i) to rule out m ≥ 7
  have hm_eq5 : m = 5 := by
    by_contra hne5
    have hm_ge7 : 7 ≤ m := by rcases hodd with ⟨t, rfl⟩; omega
    have hlhs : (m : ℝ) * (3 / 8 : ℝ) < ∑ i : Fin m, weightedDeg G w (c i) := by
      have hsum_lt : ∑ _i : Fin m, (3 / 8 : ℝ) < ∑ i : Fin m, weightedDeg G w (c i) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) ?_
        intro i _
        exact hdeg (c i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum_lt
    have hrhs : ∑ i : Fin m, weightedDeg G w (c i) ≤ 2 := by
      unfold weightedDeg
      rw [Finset.sum_comm]
      calc ∑ u : V, ∑ i : Fin m, (if G.Adj (c i) u then w u else 0)
          = ∑ u : V, ((Finset.univ.filter fun i : Fin m => G.Adj (c i) u).card : ℝ) * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u : V, (2 : ℝ) * w u := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle : ((Finset.univ.filter fun i : Fin m => G.Adj (c i) u).card : ℝ) ≤ 2 := by
              exact_mod_cast min_odd_walk_card_neighbors_le_two hcf hodd hc hmin u
            exact mul_le_mul_of_nonneg_right hle (hw u)
        _ = 2 * totalWeight w := by rw [← Finset.mul_sum]; rfl
        _ = 2 := by rw [htot]; ring
    have hm_real : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge7
    linarith
  subst hm_eq5
  -- Reindex the 5-cycle by ZMod 5
  let v : ZMod 5 → V := fun i => c ⟨i.val, i.val_lt⟩
  have hv_adj : ∀ i : ZMod 5, G.Adj (v i) (v (i + 1)) := by
    intro i
    dsimp [v]
    have hstep := hc ⟨i.val, i.val_lt⟩
    have hval : ∀ x : ZMod 5, (x + 1).val = (x.val + 1) % 5 := by decide
    simpa [hval i] using hstep
  -- No vertex can be adjacent to two consecutive vertices of the 5-cycle
  have hno_adj_consec : ∀ (u : V) (i : ZMod 5), ¬ (G.Adj u (v i) ∧ G.Adj u (v (i + 1))) := by
    intro u i ⟨h1, h2⟩
    exact hcf' (v i) (v (i + 1)) u (hv_adj i) h2.symm h1.symm
  -- Define A i = {u | u ~ v(i-1) ∧ u ~ v(i+1)}
  let A : ZMod 5 → Finset V := fun i =>
    Finset.univ.filter fun u => G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1))
  let a : ZMod 5 → ℝ := fun i => ∑ u ∈ A i, w u
  -- Pairwise disjointness of A i
  have hA_disj : ∀ i j : ZMod 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    have hi := (Finset.mem_filter.mp hui).2
    have hj := (Finset.mem_filter.mp huj).2
    have hcon_all : ∀ x y : ZMod 5, x ≠ y → ∃ k : ZMod 5,
        (k = x - 1 ∨ k = x + 1 ∨ k = y - 1 ∨ k = y + 1) ∧
        (k + 1 = x - 1 ∨ k + 1 = x + 1 ∨ k + 1 = y - 1 ∨ k + 1 = y + 1) := by decide
    rcases hcon_all i j hij with ⟨k, hk1, hk2⟩
    have hu1 : G.Adj u (v k) := by
      rcases hk1 with h | h | h | h <;> rw [h]
      · exact hi.1
      · exact hi.2
      · exact hj.1
      · exact hj.2
    have hu2 : G.Adj u (v (k + 1)) := by
      rcases hk2 with h | h | h | h <;> rw [h]
      · exact hi.1
      · exact hi.2
      · exact hj.1
      · exact hj.2
    exact hno_adj_consec u k ⟨hu1, hu2⟩
  let A_union : Finset V := Finset.univ.biUnion A
  let R : Finset V := Finset.univ \ A_union
  let r : ℝ := ∑ u ∈ R, w u
  have hA_sum : ∑ u ∈ A_union, w u = ∑ i : ZMod 5, a i := by
    rw [Finset.sum_biUnion]
    intro i _ j _ hij
    exact hA_disj i j hij
  have hsum_part : (∑ i : ZMod 5, a i) + r = 1 := by
    rw [← hA_sum]
    have h1 : (∑ u ∈ A_union, w u) + (∑ u ∈ R, w u) = ∑ u ∈ Finset.univ, w u := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext u; simp
    rw [h1]; exact htot
  -- If u ∈ A j and u ~ v i, then j = i - 1 or j = i + 1
  have hA_adj_v : ∀ (u : V) (i j : ZMod 5), u ∈ A j → G.Adj u (v i) → j = i - 1 ∨ j = i + 1 := by
    intro u i j huj hui
    have hj := (Finset.mem_filter.mp huj).2
    by_contra hne
    have hcon_all : ∀ x y : ZMod 5, ¬ (y = x - 1 ∨ y = x + 1) → ∃ k : ZMod 5,
        (k = x ∨ k = y - 1 ∨ k = y + 1) ∧ (k + 1 = x ∨ k + 1 = y - 1 ∨ k + 1 = y + 1) := by decide
    rcases hcon_all i j hne with ⟨k, hk1, hk2⟩
    have hu1 : G.Adj u (v k) := by
      rcases hk1 with h | h | h <;> rw [h]
      · exact hui
      · exact hj.1
      · exact hj.2
    have hu2 : G.Adj u (v (k + 1)) := by
      rcases hk2 with h | h | h <;> rw [h]
      · exact hui
      · exact hj.1
      · exact hj.2
    exact hno_adj_consec u k ⟨hu1, hu2⟩
  -- For every i : ZMod 5, weightedDeg (v i) = a (i - 1) + a (i + 1) + r_i
  let r_v : ZMod 5 → ℝ := fun i => ∑ u ∈ R, if G.Adj (v i) u then w u else 0
  have hr_v_nn : ∀ i : ZMod 5, 0 ≤ r_v i := fun i =>
    Finset.sum_nonneg fun u _ => by split_ifs; exact hw u; exact le_rfl
  have hdeg_v_eq : ∀ i : ZMod 5, weightedDeg G w (v i) = a (i - 1) + a (i + 1) + r_v i := by
    intro i
    unfold weightedDeg
    have hsplit : ∑ u : V, (if G.Adj (v i) u then w u else 0) =
        (∑ u ∈ A_union, if G.Adj (v i) u then w u else 0) + r_v i := by
      dsimp [r_v]
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext u; simp
    rw [hsplit]
    congr 1
    rw [Finset.sum_biUnion (fun x _ y _ hxy => hA_disj x y hxy)]
    have hterm : ∀ j : ZMod 5, (∑ u ∈ A j, if G.Adj (v i) u then w u else 0) =
        if j = i - 1 ∨ j = i + 1 then a j else 0 := by
      intro j
      by_cases hj : j = i - 1 ∨ j = i + 1
      · rw [if_pos hj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hmem := (Finset.mem_filter.mp hu).2
        have hadj : G.Adj (v i) u := by
          rcases hj with rfl | rfl
          · have : i - 1 + 1 = i := by ring
            rw [this] at hmem; exact hmem.2.symm
          · have : i + 1 - 1 = i := by ring
            rw [this] at hmem; exact hmem.1.symm
        rw [if_pos hadj]
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [if_neg]
        intro hadj
        exact hj (hA_adj_v u i j hu hadj.symm)
    simp_rw [hterm]
    have hne_pm_all : ∀ x : ZMod 5, x - 1 ≠ x + 1 := by decide
    have hsum2 : ∑ j : ZMod 5, (if j = i - 1 ∨ j = i + 1 then a j else 0) = a (i - 1) + a (i + 1) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun j : ZMod 5 => j = i - 1 ∨ j = i + 1) = {i - 1, i + 1} := by
        ext j; simp
      rw [hfilt, Finset.sum_pair (hne_pm_all i)]
    exact hsum2
  -- Every u ∈ R has at most 1 neighbor on the 5-cycle, so ∑ i, r_v i ≤ r
  have hsum_rv : ∑ i : ZMod 5, r_v i ≤ r := by
    dsimp [r_v, r]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u hu => ?_
    have huR : u ∉ A_union := (Finset.mem_sdiff.mp hu).2
    have hcard_le1 : (Finset.univ.filter fun i : ZMod 5 => G.Adj (v i) u).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      have hai : G.Adj u (v i) := (Finset.mem_filter.mp hi).2.symm
      have haj : G.Adj u (v j) := (Finset.mem_filter.mp hj).2.symm
      by_contra hij
      have hcases_all : ∀ x y : ZMod 5, x ≠ y →
          (y = x + 1 ∨ x = y + 1) ∨ (∃ k : ZMod 5, (k - 1 = x ∧ k + 1 = y) ∨ (k - 1 = y ∧ k + 1 = x)) := by decide
      rcases hcases_all i j hij with (h | h) | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hno_adj_consec u i ⟨hai, h ▸ haj⟩
      · exact hno_adj_consec u j ⟨haj, h ▸ hai⟩
      · exact huR (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1 ▸ hai, h2 ▸ haj⟩⟩)
      · exact huR (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1 ▸ haj, h2 ▸ hai⟩⟩)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.filter fun i : ZMod 5 => G.Adj (v i) u).card : ℝ) * w u
        ≤ 1 * w u := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le1) (hw u)
      _ = w u := one_mul _
  -- Step 2: r < 1/8
  have hr_lt : r < 1 / 8 := by
    have hsum_deg : (15 / 8 : ℝ) < ∑ i : ZMod 5, weightedDeg G w (v i) := by
      have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨(0 : ZMod 5)⟩)
        (fun i _ => hdeg (v i))
      have hc : ∑ _i : ZMod 5, (3 / 8 : ℝ) = 15 / 8 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
      linarith
    have hsum_eq : ∑ i : ZMod 5, weightedDeg G w (v i) = 2 * (∑ i : ZMod 5, a i) + ∑ i : ZMod 5, r_v i := by
      simp_rw [hdeg_v_eq, Finset.sum_add_distrib]
      have h1 : ∑ i : ZMod 5, a (i - 1) = ∑ i : ZMod 5, a i :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod 5)) _ _ (fun _ => rfl)
      have h2 : ∑ i : ZMod 5, a (i + 1) = ∑ i : ZMod 5, a i :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ (fun _ => rfl)
      linarith
    linarith
  -- Step 3: a j > 1/8 for all j : ZMod 5
  have ha_gt : ∀ j : ZMod 5, (1 / 8 : ℝ) < a j := by
    intro j
    have h0 := hdeg (v j); rw [hdeg_v_eq] at h0
    have h1 := hdeg (v (j - 1)); rw [hdeg_v_eq] at h1
    have h2 := hdeg (v (j + 1)); rw [hdeg_v_eq] at h2
    have hfull_a := zmod5_sum_shift a j
    have hfull_r := zmod5_sum_shift r_v j
    have he1 : j - 1 = j + 4 := (by decide : ∀ x : ZMod 5, x - 1 = x + 4) j
    have he2 : j - 1 - 1 = j + 3 := (by decide : ∀ x : ZMod 5, x - 1 - 1 = x + 3) j
    have he3 : j - 1 + 1 = j := by ring
    have he4 : j + 1 - 1 = j := by ring
    have he5 : j + 1 + 1 = j + 2 := by ring
    rw [he1] at h0
    rw [he2, he3, he1] at h1
    rw [he4, he5] at h2
    have hsum_r3 : r_v j + r_v (j + 4) + r_v (j + 1) ≤ ∑ k : ZMod 5, r_v k := by
      linarith [hfull_r, hr_v_nn (j + 2), hr_v_nn (j + 3)]
    linarith
  -- Step 4: a i + r < 3/8 for all i : ZMod 5
  have har_lt : ∀ i : ZMod 5, a i + r < 3 / 8 := by
    intro i
    have h1 := hdeg (v (i + 2)); rw [hdeg_v_eq] at h1
    have h2 := hdeg (v (i + 3)); rw [hdeg_v_eq] at h2
    have hfull_a := zmod5_sum_shift a i
    have hfull_r := zmod5_sum_shift r_v i
    have e1 : i + 2 - 1 = i + 1 := by ring
    have e2 : i + 2 + 1 = i + 3 := by ring
    have e3 : i + 3 - 1 = i + 2 := by ring
    have e4 : i + 3 + 1 = i + 4 := by ring
    simp only [e1, e2, e3, e4] at h1 h2
    have hsum_r2 : r_v (i + 2) + r_v (i + 3) ≤ ∑ k : ZMod 5, r_v k := by
      linarith [hfull_r, hr_v_nn i, hr_v_nn (i + 1), hr_v_nn (i + 4)]
    linarith
  -- Key helper: x ∈ A i cannot be adjacent to z ∈ A j unless j = i - 1 or j = i + 1
  have hA_adj_A : ∀ {x z : V} {i j : ZMod 5}, x ∈ A i → z ∈ A j → G.Adj x z → j = i - 1 ∨ j = i + 1 := by
    intro x z i j hxi hzj hxz
    have hx := (Finset.mem_filter.mp hxi).2
    have hz := (Finset.mem_filter.mp hzj).2
    by_contra hne
    have hshare_all : ∀ p q : ZMod 5, ¬ (q = p - 1 ∨ q = p + 1) →
        ∃ k : ZMod 5, (k = p - 1 ∨ k = p + 1) ∧ (k = q - 1 ∨ k = q + 1) := by decide
    rcases hshare_all i j hne with ⟨k, hk1, hk2⟩
    have hxk : G.Adj x (v k) := by rcases hk1 with h | h <;> rw [h]; exact hx.1; exact hx.2
    have hzk : G.Adj z (v k) := by rcases hk2 with h | h <;> rw [h]; exact hz.1; exact hz.2
    exact hcf' x z (v k) hxz hzk hxk
  -- Step 5: No vertex u has neighbors in both A i and A (i + 1)
  have hno_consec_A : ∀ (u : V) (i : ZMod 5),
      ¬ ((∃ x ∈ A i, G.Adj u x) ∧ (∃ y ∈ A (i + 1), G.Adj u y)) := by
    intro u i ⟨⟨x, hxi, hux⟩, ⟨y, hyi1, huy⟩⟩
    have h98 : (9 / 8 : ℝ) < weightedDeg G w u + weightedDeg G w x + weightedDeg G w y := by
      linarith [hdeg u, hdeg x, hdeg y]
    have hbound : weightedDeg G w u + weightedDeg G w x + weightedDeg G w y ≤ 1 + r := by
      unfold weightedDeg
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1r : (1 : ℝ) + r = ∑ z : V, (w z + if z ∈ R then w z else 0) := by
        rw [Finset.sum_add_distrib, ← htot]
        unfold totalWeight
        congr 1
        rw [← Finset.sum_filter]
        dsimp [r]; congr 1; ext z; simp
      rw [h1r]
      refine Finset.sum_le_sum fun z _ => ?_
      have h_ux : ¬ (G.Adj u z ∧ G.Adj x z) := fun ⟨h1, h2⟩ => hcf' u x z hux h2 h1
      have h_uy : ¬ (G.Adj u z ∧ G.Adj y z) := fun ⟨h1, h2⟩ => hcf' u y z huy h2 h1
      by_cases hzR : z ∈ R
      · rw [if_pos hzR]
        by_cases h1 : G.Adj u z
        · have h2 : ¬ G.Adj x z := fun h => h_ux ⟨h1, h⟩
          have h3 : ¬ G.Adj y z := fun h => h_uy ⟨h1, h⟩
          simp [h1, h2, h3, hw z]
        · rw [if_neg h1, zero_add]
          by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;> simp [h2, h3] <;> linarith [hw z]
      · rw [if_neg hzR, add_zero]
        have hzA : z ∈ A_union := by
          by_contra hnot
          exact hzR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)
        rcases Finset.mem_biUnion.mp hzA with ⟨j, _, hzj⟩
        have h_xy : ¬ (G.Adj x z ∧ G.Adj y z) := by
          intro ⟨hxz, hyz⟩
          have h1 := hA_adj_A hxi hzj hxz
          have h2 := hA_adj_A hyi1 hzj hyz
          have hdisj_all : ∀ p q : ZMod 5, ¬ ((q = p - 1 ∨ q = p + 1) ∧ (q = p + 1 - 1 ∨ q = p + 1 + 1)) := by decide
          exact hdisj_all i j ⟨h1, h2⟩
        by_cases h1 : G.Adj u z
        · have h2 : ¬ G.Adj x z := fun h => h_ux ⟨h1, h⟩
          have h3 : ¬ G.Adj y z := fun h => h_uy ⟨h1, h⟩
          simp [h1, h2, h3]
        · by_cases h2 : G.Adj x z
          · have h3 : ¬ G.Adj y z := fun h => h_xy ⟨h2, h⟩
            simp [h1, h2, h3]
          · by_cases h3 : G.Adj y z <;> simp [h1, h2, h3, hw z]
    linarith
  -- Step 6: Every u has a unique j such that I(u) = {j - 1, j + 1}
  let I : V → Finset (ZMod 5) := fun u => Finset.univ.filter fun k => ∃ x ∈ A k, G.Adj u x
  have hI_ex : ∀ u : V, ∃ j : ZMod 5, I u = {j - 1, j + 1} := by
    intro u
    -- No two consecutive elements in I u
    have hno : ∀ k : ZMod 5, ¬ (k ∈ I u ∧ k + 1 ∈ I u) := by
      intro k ⟨h1, h2⟩
      exact hno_consec_A u k ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    -- I u cannot be empty
    have hne_empty : (I u).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle : weightedDeg G w u ≤ r := by
        unfold weightedDeg
        dsimp [r]
        have hsub : ∑ x : V, (if G.Adj u x then w x else 0) ≤ ∑ x ∈ R, w x := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hw x)
          intro x hx
          have hux := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ x, fun hxA => ?_⟩
          rcases Finset.mem_biUnion.mp hxA with ⟨k, _, hxk⟩
          have hk : k ∈ I u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hxk, hux⟩
          rw [hempty] at hk; exact Finset.notMem_empty k hk
        exact hsub
      linarith [hdeg u, hr_lt]
    -- I u cannot be a singleton {k}
    have hne_single : ∀ k : ZMod 5, I u ≠ {k} := by
      intro k heq
      have hle : weightedDeg G w u ≤ a k + r := by
        unfold weightedDeg
        have hdisj : Disjoint (A k) R := by
          rw [Finset.disjoint_left]
          intro x hxk hxR
          exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxk⟩)
        have hsum_ar : a k + r = ∑ x ∈ A k ∪ R, w x := by
          rw [Finset.sum_union hdisj]
        rw [hsum_ar, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hw x)
        intro x hx
        have hux := (Finset.mem_filter.mp hx).2
        by_cases hxR : x ∈ R
        · exact Finset.mem_union_right _ hxR
        · have hxA : x ∈ A_union := by
            by_contra hn; exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hn⟩)
          rcases Finset.mem_biUnion.mp hxA with ⟨k', _, hxk'⟩
          have hk' : k' ∈ I u := Finset.mem_filter.mpr ⟨Finset.mem_univ k', x, hxk', hux⟩
          rw [heq, Finset.mem_singleton] at hk'
          subst hk'
          exact Finset.mem_union_left _ hxk'
      linarith [hdeg u, har_lt k]
    -- A nonempty, non-singleton subset of ZMod 5 with no consecutive elements must be {j - 1, j + 1}!
    have hpair : ∀ S : Finset (ZMod 5), S.Nonempty → (∀ k, S ≠ {k}) →
        (∀ k, ¬ (k ∈ S ∧ k + 1 ∈ S)) → ∃ j : ZMod 5, S = {j - 1, j + 1} := by
      decide
    exact hpair (I u) hne_empty hne_single hno
  let φ : V → ZMod 5 := fun u => Classical.choose (hI_ex u)
  have hφ : ∀ u : V, I u = {φ u - 1, φ u + 1} := fun u => Classical.choose_spec (hI_ex u)
  -- Helper: N(u) ⊆ A(φ u - 1) ∪ A(φ u + 1) ∪ R
  have hN_sub : ∀ u x : V, G.Adj u x → x ∈ A (φ u - 1) ∨ x ∈ A (φ u + 1) ∨ x ∈ R := by
    intro u x hux
    by_cases hxR : x ∈ R
    · exact Or.inr (Or.inr hxR)
    · have hxA : x ∈ A_union := by
        by_contra hn; exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hn⟩)
      rcases Finset.mem_biUnion.mp hxA with ⟨k, _, hxk⟩
      have hk : k ∈ I u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hxk, hux⟩
      rw [hφ u, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Or.inl hxk
      · exact Or.inr (Or.inl hxk)
  -- Step 7: φ is a C5-homomorphism!
  refine ⟨φ, fun u u' huu' => ?_⟩
  -- For any adjacent u, u', N(u) and N(u') are disjoint, so w(N(u)) + w(N(u')) ≤ w(S) for any S containing both!
  have hsum_deg_uu' : (3 / 4 : ℝ) < weightedDeg G w u + weightedDeg G w u' := by
    linarith [hdeg u, hdeg u']
  -- Helper: if S ⊆ Finset.univ contains all neighbors of u and u', then 3/4 < ∑ x ∈ S, w x
  have hN_union_gt : ∀ K : Finset (ZMod 5),
      φ u - 1 ∈ K → φ u + 1 ∈ K → φ u' - 1 ∈ K → φ u' + 1 ∈ K →
      (3 / 4 : ℝ) < (∑ k ∈ K, a k) + r := by
    intro K h1 h2 h3 h4
    let S : Finset V := (K.biUnion A) ∪ R
    have hdisj_KR : Disjoint (K.biUnion A) R := by
      rw [Finset.disjoint_left]
      intro x hxK hxR
      rcases Finset.mem_biUnion.mp hxK with ⟨k, _, hxk⟩
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxk⟩)
    have hS_sum : ∑ x ∈ S, w x = (∑ k ∈ K, a k) + r := by
      rw [Finset.sum_union hdisj_KR, Finset.sum_biUnion (fun x _ y _ hxy => hA_disj x y hxy)]
    have hle : weightedDeg G w u + weightedDeg G w u' ≤ ∑ x ∈ S, w x := by
      unfold weightedDeg
      rw [← Finset.sum_add_distrib]
      calc ∑ x : V, ((if G.Adj u x then w x else 0) + (if G.Adj u' x then w x else 0))
          ≤ ∑ x : V, (if x ∈ S then w x else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hnotboth : ¬ (G.Adj u x ∧ G.Adj u' x) := fun ⟨ha, hb⟩ => hcf' u u' x huu' hb ha
            by_cases hux : G.Adj u x
            · have hu'x : ¬ G.Adj u' x := fun h => hnotboth ⟨hux, h⟩
              have hxS : x ∈ S := by
                rcases hN_sub u x hux with h | h | h
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ u - 1, h1, h⟩)
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ u + 1, h2, h⟩)
                · exact Finset.mem_union_right _ h
              simp [hux, hu'x, hxS]
            · by_cases hu'x : G.Adj u' x
              · have hxS : x ∈ S := by
                  rcases hN_sub u' x hu'x with h | h | h
                  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ u' - 1, h3, h⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ u' + 1, h4, h⟩)
                  · exact Finset.mem_union_right _ h
                simp [hux, hu'x, hxS]
              · simp only [hux, hu'x, ↓reduceIte, add_zero]
                split_ifs; exact hw x; exact le_rfl
        _ = ∑ x ∈ S, w x := by rw [← Finset.sum_filter]; congr 1; ext x; simp
    linarith
  -- Rule out φ u' = φ u, φ u' = φ u + 2, φ u' = φ u - 2!
  have hne_pm_all : ∀ x : ZMod 5, x - 1 ≠ x + 1 := by decide
  have hd1_all : ∀ x : ZMod 5, x - 1 ∉ ({x + 1, x + 3} : Finset (ZMod 5)) := by decide
  have hd2_all : ∀ x : ZMod 5, x + 1 ≠ x + 3 := by decide
  have hsub1_all : ∀ x : ZMod 5, x - 1 = x + 4 := by decide
  have hne0 : φ u' ≠ φ u := by
    intro heq
    let j := φ u
    have hgt := hN_union_gt {j - 1, j + 1} (by simp [j]) (by simp [j]) (by simp [heq, j]) (by simp [heq, j])
    have hsum_K : (∑ k ∈ ({j - 1, j + 1} : Finset (ZMod 5)), a k) + r = 1 - a j - a (j + 2) - a (j + 3) := by
      rw [Finset.sum_pair (hne_pm_all j)]
      have hfull := zmod5_sum_shift a j
      rw [hsub1_all j]; linarith [hsum_part]
    linarith [ha_gt j, ha_gt (j + 2), ha_gt (j + 3)]
  have hne2 : φ u' ≠ φ u + 2 := by
    intro heq
    let j := φ u
    let K : Finset (ZMod 5) := {j - 1, j + 1, j + 3}
    have hgt := hN_union_gt K (by simp [K, j]) (by simp [K, j])
      (by simp [K, heq, j]; right; left; ring) (by simp [K, heq, j]; right; right; ring)
    have hsum_K : (∑ k ∈ K, a k) + r = 1 - a j - a (j + 2) := by
      have hfull := zmod5_sum_shift a j
      dsimp [K]
      rw [Finset.sum_insert (hd1_all j), Finset.sum_pair (hd2_all j), hsub1_all j]
      linarith [hsum_part]
    linarith [ha_gt j, ha_gt (j + 2)]
  have hne3 : φ u' ≠ φ u - 2 := by
    intro heq
    let j := φ u'
    have hφu : φ u = j + 2 := by dsimp [j]; rw [heq]; ring
    let K : Finset (ZMod 5) := {j - 1, j + 1, j + 3}
    have hgt := hN_union_gt K
      (by simp [K, hφu]; right; left; ring) (by simp [K, hφu]; right; right; ring)
      (by simp [K, j]) (by simp [K, j])
    have hsum_K : (∑ k ∈ K, a k) + r = 1 - a j - a (j + 2) := by
      have hfull := zmod5_sum_shift a j
      dsimp [K]
      rw [Finset.sum_insert (hd1_all j), Finset.sum_pair (hd2_all j), hsub1_all j]
      linarith [hsum_part]
    linarith [ha_gt j, ha_gt (j + 2)]
  -- In ZMod 5, the only remaining possibilities for φ u' are φ u + 1 or φ u - 1!
  have hrem_all : ∀ x y : ZMod 5, y ≠ x → y ≠ x + 2 → y ≠ x - 2 → y = x + 1 ∨ y = x - 1 := by decide
  exact hrem_all (φ u) (φ u') hne0 hne2 hne3

end WeightedHaggkvist

end Erdos23
