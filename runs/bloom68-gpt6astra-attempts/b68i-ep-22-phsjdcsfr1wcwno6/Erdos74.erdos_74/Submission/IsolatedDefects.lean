import Submission.FiniteBipartite
import Submission.IsolatedDefectDistance

/-!
# Isolated three-color defects

We minimize the number of monochromatic edges of a three-color assignment
whose defects are separated from color `2`. An empty annulus permits a binary
repair with fewer defects. The radius grows recursively rather than
exponentially: this lets minimality give the stronger conclusion `beta P = k`.
No bound on this universal radius is needed here.
-/

namespace E74
open SimpleGraph
universe u v

/-- A universal radius sufficient for the isolated-defect descent. -/
def radius : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * (2 * radius n + 4)

theorem radius_pos (n : ℕ) : 1 ≤ radius n := by
  cases n with
  | zero => exact le_rfl
  | succ n => simp only [radius]; nlinarith

theorem radius_mono : Monotone radius := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [radius]
  nlinarith

/-- Every strict decrease of the defect count leaves enough room for the
empty-annulus repair. -/
theorem radius_room {t k : ℕ} (h : t < k) :
    (t + 1) * (2 * radius t + 4) ≤ radius k :=
  radius_mono (Nat.succ_le_of_lt h)

namespace IsolatedDefects
variable {V : Type u} {C : Type v}

theorem mem_bad_endpoints [Fintype V] (G : SimpleGraph V) (c : V → C) (v : V) :
    v ∈ endpoints (badEdges G c) ↔ ∃ w, G.Adj v w ∧ c v = c w := by
  classical
  rw [mem_endpoints]
  constructor
  · rintro ⟨e, he, hv⟩
    induction e using Sym2.ind with
    | _ x y =>
      have he' := (mem_badEdges G c x y).mp he
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, he'⟩
      · exact ⟨x, he'.1.symm, he'.2.symm⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨s(v, w), (mem_badEdges G c v w).mpr ⟨hw, hc⟩, by simp⟩

/-- No third-colored vertex can be reached from a defect endpoint by a walk
of length at most `2*r`. The count is deliberately not part of this predicate. -/
def Isolated [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (r : ℕ) : Prop :=
  ∀ s ∈ endpoints (badEdges G c), ∀ v, ∀ p : G.Walk s v,
    c v = 2 → 2 * r < p.length

/-- A binary assignment agreeing with a three-color assignment wherever the
latter is binary. Its values outside that region do not matter. -/
def binary (c : V → Fin 3) (v : V) : Fin 2 :=
  ⟨(c v).val % 2, Nat.mod_lt _ (by decide)⟩

theorem binary_val (c : V → Fin 3) {v : V} (hv : (c v).val < 2) :
    (binary c v).val = (c v).val := Nat.mod_eq_of_lt hv

noncomputable def layer [Fintype V] (G : SimpleGraph V) (c : V → Fin 3)
    (r : ℕ) (v : V) : ℕ :=
  DefectDistance.level G (endpoints (badEdges G c) : Set V) (2 * r + 1) v

noncomputable def ballGraph [Fintype V] (G : SimpleGraph V) (c : V → Fin 3)
    (r : ℕ) : SimpleGraph V :=
  onSet G {v | layer G c r v ≤ r}

theorem layer_root [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (r : ℕ)
    {s : V} (hs : s ∈ endpoints (badEdges G c)) : layer G c r s = 0 :=
  DefectDistance.level_eq_zero G _ _ hs

theorem layer_adj [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (r : ℕ)
    {v w : V} (h : G.Adj v w) : layer G c r v ≤ layer G c r w + 1 :=
  DefectDistance.level_adj G _ _ h

theorem layer_walk [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (r : ℕ)
    {v w : V} (p : G.Walk v w) : layer G c r w ≤ layer G c r v + p.length :=
  DefectDistance.level_walk G _ _ p

theorem binary_near [Fintype V] {G : SimpleGraph V} {c : V → Fin 3} {r : ℕ}
    (hsep : Isolated G c r) {v : V} (hv : layer G c r v ≤ 2 * r) :
    (c v).val < 2 := by
  obtain ⟨s, hs, p, hp⟩ := DefectDistance.exists_shortest G
    (endpoints (badEdges G c) : Set V) (2 * r + 1) (v := v) (by exact Nat.lt_succ_of_le hv)
  by_contra hc
  have hcv : c v = 2 := by
    apply Fin.ext
    change (c v).val = 2
    have := (c v).isLt
    omega
  have := hsep s hs v p hcv
  change p.length = layer G c r v at hp
  omega

theorem badEdges_ball_subset [Fintype V] {G : SimpleGraph V} {c : V → Fin 3}
    {r : ℕ} (hsep : Isolated G c r) :
    badEdges (ballGraph G c r) (binary c) ⊆ badEdges G c := by
  intro e
  induction e using Sym2.ind with
  | _ v w =>
    intro he
    obtain ⟨hvw, hc⟩ := (mem_badEdges _ _ v w).mp he
    obtain ⟨hg, hv, hw⟩ := hvw
    change layer G c r v ≤ r at hv
    change layer G c r w ≤ r at hw
    have hv' := binary_near hsep (v := v) (by omega)
    have hw' := binary_near hsep (v := w) (by omega)
    apply (mem_badEdges G c v w).mpr
    refine ⟨hg, Fin.ext ?_⟩
    have heq := congrArg Fin.val hc
    simpa only [binary_val c hv', binary_val c hw'] using heq

/-- With at most one isolated bad edge, recoloring one endpoint with color 2
makes the assignment proper. -/
theorem colorable_of_small_bad [Fintype V] {G : SimpleGraph V} {c : V → Fin 3}
    {r : ℕ} (hr : 1 ≤ r) (hsep : Isolated G c r)
    (hsmall : (badEdges G c).card ≤ 1) : G.Colorable 3 := by
  classical
  by_cases hempty : badEdges G c = ∅
  · refine ⟨Coloring.mk c ?_⟩
    intro v w h heq
    have hm := (mem_badEdges G c v w).mpr ⟨h, heq⟩
    simp [hempty] at hm
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := (mem_badEdges G c x y).mp he
      have hx : x ∈ endpoints (badEdges G c) :=
        (mem_bad_endpoints G c x).mpr ⟨y, hxy⟩
      have hneighbor : ∀ w, G.Adj x w → c w ≠ 2 := by
        intro w hw hc
        have hlen := hsep x hx w hw.toWalk hc
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
        omega
      refine ⟨Coloring.mk (fun v => if v = x then 2 else c v) ?_⟩
      intro v w hvw
      by_cases hv : v = x
      · subst v
        have hw : w ≠ x := hvw.ne.symm
        simpa [hw] using (hneighbor w hvw).symm
      · by_cases hw : w = x
        · subst w
          simpa [hv] using hneighbor v hvw.symm
        · simp only [if_neg hv, if_neg hw]
          intro hc
          have he' := (mem_badEdges G c v w).mpr ⟨hvw, hc⟩
          have heq := Finset.card_le_one.mp hsmall _ he' _ he
          rcases Sym2.eq_iff.mp heq with h | h
          · exact hv h.1
          · exact hw h.2

/-- The old color `o` is in {0,1,2}; the new binary color is `n`.
`l` is the vertex's distance level. -/
def patch (o n l a h : ℕ) : ℕ :=
  if l < a then n
  else if a + 2*h + 3 < l then o
  else if o = n then o
  else if l ≤ a + 2*h then 1-o
  else if l = a + 2*h + 1 then (if o = 0 then 2 else 0)
  else if l = a + 2*h + 2 then (if o = 0 then 2 else 1)
  else o

set_option maxHeartbeats 4000000 in
/-- Full inner/outer-boundary and transition assertion, for arbitrary natural
levels and annulus parameters, not just bounded test values. -/
theorem patch_edge_iff
    (o₁ o₂ n₁ n₂ x y a h : ℕ)
    (ho₁ : o₁ < 3) (ho₂ : o₂ < 3)
    (hn₁ : n₁ < 2) (hn₂ : n₂ < 2)
    (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hxy : x ≤ y+1) (hyx : y ≤ x+1)
    (hbad : o₁ = o₂ → x = 0 ∧ y = 0)
    (hbin₁ : x ≤ a+2*h+3 → o₁ < 2)
    (hbin₂ : y ≤ a+2*h+3 → o₂ < 2)
    (hempty : max x y ≤ a+2*h+3 → a ≤ min x y → n₁ ≠ n₂) :
    patch o₁ n₁ x a h = patch o₂ n₂ y a h ↔
      min x y < a ∧ n₁ = n₂ := by
  interval_cases o₁ <;> interval_cases o₂ <;>
    interval_cases n₁ <;> interval_cases n₂ <;>
    simp_all [patch] <;> (try split_ifs) <;> (try simp_all) <;> omega

set_option maxHeartbeats 1000000 in
/-- All colors remain among the three allowed colors. -/
theorem patch_lt_three (o n l a h : ℕ)
    (ho : o < 3) (hn : n < 2) : patch o n l a h < 3 := by
  unfold patch
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- Every color-2 vertex introduced by patching is in one of the two far
transition layers. -/
theorem new_third_far (o n l a h : ℕ)
    (ho : o < 3) (hn : n < 2) (hnew : patch o n l a h = 2)
    (_hold : o ≠ 2) : a+2*h+1 ≤ l := by
  unfold patch at hnew
  split_ifs at hnew <;> omega


/-- Graph-level annular repair. A binary cut of the ball with `t` bad edges
produces at most `t` new defects, isolated at their own required radius. -/
theorem repair [Fintype V] {G : SimpleGraph V} {c : V → Fin 3} {r t : ℕ}
    (hsep : Isolated G c r) (d : V → Fin 2)
    (hd : (badEdges (ballGraph G c r) d).card = t)
    (hroom : (t + 1) * (2 * radius t + 4) ≤ r) :
    ∃ c' : V → Fin 3, (badEdges G c').card ≤ t ∧
      Isolated G c' (radius (badEdges G c').card) := by
  classical
  let l := layer G c r
  let P := ballGraph G c r
  let edgeLevel : Sym2 V → ℕ :=
    Sym2.lift ⟨fun v w => min (l v) (l w), fun v w => min_comm _ _⟩
  obtain ⟨a, ha, har, hempty⟩ := DefectDistance.empty_block (badEdges P d)
    edgeLevel (radius t) r (by simpa only [P, hd] using hroom)
  have har' : a ≤ r := by omega
  have hbin {v : V} (hv : l v ≤ r) : (c v).val < 2 :=
    binary_near hsep (by change l v ≤ 2 * r; omega)
  have hzero {v w : V} (hvw : G.Adj v w) (hc : (c v).val = (c w).val) :
      l v = 0 ∧ l w = 0 := by
    have hc' : c v = c w := Fin.ext hc
    exact ⟨layer_root G c r ((mem_bad_endpoints G c v).mpr ⟨w, hvw, hc'⟩),
      layer_root G c r ((mem_bad_endpoints G c w).mpr ⟨v, hvw.symm, hc'.symm⟩)⟩
  have hannulus {v w : V} (hvw : G.Adj v w)
      (hmax : max (l v) (l w) ≤ a + 2 * radius t + 3)
      (hmin : a ≤ min (l v) (l w)) : (d v).val ≠ (d w).val := by
    intro heq
    have hp : P.Adj v w := ⟨hvw, by change l v ≤ r; omega,
      by change l w ≤ r; omega⟩
    have he : s(v, w) ∈ badEdges P d :=
      (mem_badEdges P d v w).mpr ⟨hp, Fin.ext heq⟩
    apply hempty s(v, w) he
    change a ≤ min (l v) (l w) ∧ min (l v) (l w) ≤ a + 2 * radius t + 3
    exact ⟨hmin, by omega⟩
  let c' : V → Fin 3 := fun v =>
    ⟨patch (c v).val (d v).val (l v) a (radius t),
      patch_lt_three _ _ _ _ _ (c v).isLt (d v).isLt⟩
  have hiff {v w : V} (hvw : G.Adj v w) :
      c' v = c' w ↔ min (l v) (l w) < a ∧ d v = d w := by
    have h := patch_edge_iff (c v).val (c w).val (d v).val (d w).val
      (l v) (l w) a (radius t) (c v).isLt (c w).isLt (d v).isLt (d w).isLt
      ha (radius_pos t) (layer_adj G c r hvw) (layer_adj G c r hvw.symm)
      (hzero hvw) (fun hv => hbin (by omega)) (fun hw => hbin (by omega))
      (hannulus hvw)
    constructor
    · intro heq
      obtain ⟨hl, hd⟩ := h.mp (congrArg Fin.val heq)
      exact ⟨hl, Fin.ext hd⟩
    · rintro ⟨hl, hd⟩
      exact Fin.ext (h.mpr ⟨hl, congrArg Fin.val hd⟩)
  have hbadLevels {v w : V} (hvw : G.Adj v w) (hc : c' v = c' w) :
      l v ≤ a ∧ l w ≤ a := by
    have := (hiff hvw).mp hc
    have hv : l v ≤ l w + 1 := layer_adj G c r hvw
    have hw : l w ≤ l v + 1 := layer_adj G c r hvw.symm
    omega
  have hsub : badEdges G c' ⊆ badEdges P d := by
    intro e
    induction e using Sym2.ind with
    | _ v w =>
      intro he
      obtain ⟨hvw, hc⟩ := (mem_badEdges G c' v w).mp he
      obtain ⟨hv, hw⟩ := hbadLevels hvw hc
      exact (mem_badEdges P d v w).mpr
        ⟨⟨hvw, hv.trans har', hw.trans har'⟩, ((hiff hvw).mp hc).2⟩
  have hcount : (badEdges G c').card ≤ t :=
    (Finset.card_le_card hsub).trans_eq hd
  have hthird {v : V} (hv : c' v = 2) : a + 2 * radius t + 1 ≤ l v := by
    by_cases hc : c v = 2
    · have hout : r < l v := by
        by_contra hn
        have hb := hbin (v := v) (by omega)
        have hcval : (c v).val = 2 := congrArg Fin.val hc
        omega
      omega
    · have hp : patch (c v).val (d v).val (l v) a (radius t) = 2 :=
        congrArg Fin.val hv
      exact new_third_far _ _ _ _ _ (c v).isLt (d v).isLt hp
        (fun h => hc (Fin.ext h))
  refine ⟨c', hcount, ?_⟩
  intro s hs v p hv
  obtain ⟨w, hsw, hcw⟩ := (mem_bad_endpoints G c' s).mp hs
  have hslevel := (hbadLevels hsw hcw).1
  have hvlevel := hthird hv
  have hp : l v ≤ l s + p.length := layer_walk G c r p
  have hrad := radius_mono hcount
  omega

/-- In the ball, decreasing-label paths avoid every bad edge of the supplied
binary cut: every such edge has both endpoints at label zero. Vertices outside
the ball are isolated, so the same bound holds on all components accessible
from the original defect endpoints in the ambient formulation. -/
theorem ball_good_radius [Fintype V] {G : SimpleGraph V} {c : V → Fin 3} {r : ℕ}
    (hsep : Isolated G c r) :
    ∀ v, (∃ s ∈ endpoints (badEdges G c),
      ((ballGraph G c r).deleteEdges
        (badEdges (ballGraph G c r) (binary c) : Set (Sym2 V))).Reachable s v) →
      ∃ s ∈ endpoints (badEdges G c),
        ∃ p : ((ballGraph G c r).deleteEdges
          (badEdges (ballGraph G c r) (binary c) : Set (Sym2 V))).Walk s v,
          p.length ≤ r := by
  classical
  let S := endpoints (badEdges G c)
  let l := layer G c r
  let P := ballGraph G c r
  let A := P.deleteEdges (badEdges P (binary c) : Set (Sym2 V))
  have hsub := badEdges_ball_subset hsep
  have hA {v w : V} (hvw : G.Adj v w) (hv : l v ≤ r) (hw : l w ≤ r)
      (hpos : 0 < l v) : A.Adj v w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨⟨hvw, hv, hw⟩, ?_⟩
    intro he
    have he' := (mem_badEdges G c v w).mp (hsub he)
    have hs := (mem_bad_endpoints G c v).mpr ⟨w, he'⟩
    have hz : l v = 0 := layer_root G c r hs
    omega
  have hclosed {v w : V} (h : A.Adj v w) : l w ≤ r :=
    (SimpleGraph.deleteEdges_adj.mp h).1.2.2
  intro v ⟨s, hs, hp⟩
  obtain ⟨p⟩ := hp
  have hs0 : l s = 0 := layer_root G c r hs
  have hv : l v ≤ r := DefectDistance.walk_closed G (S : Set V) (2 * r + 1)
    A r (fun {_ _} h => hclosed h) p (by change l s ≤ r; omega)
  obtain ⟨s', hs', p', hp'⟩ := DefectDistance.short_walk G (S : Set V) (2 * r + 1)
    A r (by omega) (fun {_ _} h hv hw hp => hA h hv hw hp) hv
  exact ⟨s', hs', p', hp'.trans hv⟩

/-- A binary initial assignment exists even for the empty ambient type. Natural
minimization selects a state without any a priori bound on the vertex count. -/
theorem minimal_state [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (c : V → Fin 3), (badEdges G c).card = k ∧
      Isolated G c (radius k) ∧
      ∀ (j : ℕ) (d : V → Fin 3), (badEdges G d).card = j →
        Isolated G d (radius j) → k ≤ j := by
  classical
  let c₀ : V → Fin 3 := fun _ => 0
  have hex : ∃ k : ℕ, ∃ c : V → Fin 3,
      (badEdges G c).card = k ∧ Isolated G c (radius k) := by
    refine ⟨(badEdges G c₀).card, c₀, rfl, ?_⟩
    intro s hs v p hv
    have : (0 : Fin 3) = 2 := hv
    exact ((by decide : (0 : Fin 3) ≠ 2) this).elim
  let k := Nat.find hex
  obtain ⟨c, hc, hsep⟩ := Nat.find_spec hex
  refine ⟨k, c, hc, hsep, ?_⟩
  intro j d hd hs
  exact Nat.find_min' hex ⟨d, hd, hs⟩

end IsolatedDefects

/-- The isolated-three-color-defect local obstruction. The universal recursive
radius actually gives `beta P = k`; only the weaker requested inequalities are
exposed here. `P` retains the ambient vertex type, with isolated exterior
vertices, and its supplied binary cut need not be asserted optimal. -/
theorem local_obstruction {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) :
    ∃ (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V) (k : ℕ),
      P ≤ G ∧ 2 ≤ beta P ∧ beta P ≤ k ∧ k < 2 * beta P ∧
      S.card ≤ 2 * k ∧
      (∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S) ∧
      (∀ v, (∃ s ∈ S, (P.deleteEdges (badEdges P c : Set (Sym2 V))).Reachable s v) →
        ∃ s ∈ S, ∃ p : (P.deleteEdges (badEdges P c : Set (Sym2 V))).Walk s v,
          p.length ≤ radius k) := by
  classical
  obtain ⟨k, c, hc, hsep, hmin⟩ := IsolatedDefects.minimal_state G
  have hk : 2 ≤ k := by
    by_contra hn
    have hsmall : (badEdges G c).card ≤ 1 := by omega
    exact hG (IsolatedDefects.colorable_of_small_bad (radius_pos k) hsep hsmall)
  let P := IsolatedDefects.ballGraph G c (radius k)
  let b := IsolatedDefects.binary c
  let S := endpoints (badEdges G c)
  have hsub : badEdges P b ⊆ badEdges G c := IsolatedDefects.badEdges_ball_subset hsep
  have hle : beta P ≤ k :=
    (beta_le P b).trans ((Finset.card_le_card hsub).trans_eq hc)
  have hge : k ≤ beta P := by
    by_contra hn
    have ht : beta P < k := by omega
    obtain ⟨d, hd⟩ := exists_optimal P
    obtain ⟨c', hc', hs'⟩ := IsolatedDefects.repair hsep d hd (radius_room ht)
    have hminimal := hmin (badEdges G c').card c' rfl hs'
    omega
  refine ⟨P, b, S, k, onSet_le G _, hk.trans hge, hle, by omega, ?_, ?_, ?_⟩
  · exact (endpoints_card (badEdges G c)).trans_eq (congrArg (2 * ·) hc)
  · intro v w hvw hb
    have he := (mem_badEdges G c v w).mp
      (hsub ((mem_badEdges P b v w).mpr ⟨hvw, hb⟩))
    exact ⟨(IsolatedDefects.mem_bad_endpoints G c v).mpr ⟨w, he⟩,
      (IsolatedDefects.mem_bad_endpoints G c w).mpr ⟨v, he.1.symm, he.2.symm⟩⟩
  · exact IsolatedDefects.ball_good_radius hsep

end E74
