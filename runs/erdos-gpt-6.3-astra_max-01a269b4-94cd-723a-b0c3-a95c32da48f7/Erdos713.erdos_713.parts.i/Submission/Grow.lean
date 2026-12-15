import Submission.Tracks

/-! Grow a track one independent copy at a time, fixing the terminal position. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {x y t c : V}

private lemma off_carriers (D : IsDim d) (hz : d {L,M} = 0) {v : V} (hp : 0 < d {v}) :
    v ≠ L ∧ v ≠ M := by
  have hn : v ∉ ({L,M} : Finset V) :=
    fun hv => hp.not_ge ((D.mono (singleton_subset_iff.mpr hv)).trans_eq hz)
  simpa only [mem_insert, mem_singleton, not_or] using hn

/-- The new position and color each have positive rank even over the other
three vertices. The box needs only to have positive rank over the start. -/
private lemma step_free (D : IsDim d) (hw : P.Wide) (H : CellStep G d L M P x y t c) :
    (∀ v ∈ ({y,t,c} : Finset V), 0 < relD d {x} {v}) ∧ y ≠ c := by
  have hy : 0 < relD d {x,t,c} {y} := by
    dcalc [H.rank, H.dt, H.dtx, H.dtc, D.sm {x} {c} {t}, hw.hb]
  have hc : 0 < relD d {x,t,y} {c} := by
    dcalc [H.rank, H.dt, H.dtx, H.dty, D.sm {x} {y} {t}, hw.hh]
  refine ⟨?_, fun e => D.pos_not_mem hy (by simp [e])⟩
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hy.trans_le (D.more (by simp) _)
  · dcalc [H.dtx, H.dx, hw.tx]
  · exact hc.trans_le (D.more (by simp) _)

/-- Copy the step over its start, independently of the old support `S`.
The change in rank is the gain plus a telescoping endpoint correction. -/
private lemma copy_step (R : Room G d) (hz : d {L,M} = 0) (hw : P.Wide) {i : ℕ}
    (H : CellStep G d (carrier L M i) (carrier M L i) P x y t c)
    (S : Finset V) (hx : x ∈ S) :
    ∃ y t c, CellStep G d (carrier L M i) (carrier M L i) P x y t c ∧ y ≠ c ∧
      (∀ v ∈ ({y,t,c} : Finset V), v ∉ S ∧ v ≠ L ∧ v ≠ M) ∧
      d (S ∪ {y,t,c}) = d S + P.gain + (d {y} - d {x})/2 := by
  obtain ⟨f, hf, hL, hM⟩ := R.copyLM {x} S hz
  have H' := H.map hf.toReplica (by unfold carrier; split <;> assumption)
    (by unfold carrier; split <;> assumption)
  rw [hf.fix x (mem_singleton_self _)] at H'
  have hS : {x} ∪ S = S := union_eq_right.mpr (singleton_subset_iff.mpr hx)
  obtain ⟨hpos, hne⟩ := step_free R.toIsDim hw H
  refine ⟨f y, f t, f c, H', hf.inj.ne hne, ?_, ?_⟩
  · intro w hw'
    have hu : w ∈ ({y,t,c} : Finset V).image f := by
      simpa only [image_insert, image_singleton] using hw'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    have e := hf.fresh1 v
    rw [hS] at e
    have hp : 0 < relD d S {f v} := by dcalc [hpos v hv, e]
    exact ⟨R.pos_not_mem hp, off_carriers R.toIsDim hz (hp.trans_le (R.rel_bound _ _))⟩
  · have e := hf.fresh {y,t,c}
    rw [hS] at e
    unfold Profile.gain
    dcalc [e, H.rank, H.dx, H'.dy]

-- Only a finite prefix of each coordinate of a route matters.
private def extendAt (a : ℕ → V) (n : ℕ) (u : V) (i : ℕ) :=
  if i < n then a i else u

private def snoc (r : Route V) (k : ℕ) (y t c : V) : Route V :=
  ⟨extendAt r.p (k+1) y, extendAt r.t k t, extendAt r.c k c⟩

private lemma image_extendAt (a : ℕ → V) (n : ℕ) (u : V) :
    (range (n+1)).image (extendAt a n u) = insert u ((range n).image a) := by
  rw [range_add_one, image_insert]
  congr 1
  · simp [extendAt]
  · exact image_congr fun i hi => if_pos (mem_range.mp hi)

private lemma snoc_support (r : Route V) (k : ℕ) (y t c : V) :
    (snoc r k y t c).support (k+1) = r.support k ∪ {y,t,c} := by
  simp only [Route.support, Route.body, Route.positions, Route.boxes, Route.colors, snoc,
    image_extendAt]
  dnorm

/-- An equality of extended coordinates must be entirely old or entirely new. -/
private lemma extendAt_eq {S : Finset V} {a b : ℕ → V} {m n i j : ℕ} {u v : V}
    (ha : ∀ i, i < m → a i ∈ S) (hb : ∀ j, j < n → b j ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (he : extendAt a m u i = extendAt b n v j) :
    (i < m ∧ j < n ∧ a i = b j) ∨ (m ≤ i ∧ n ≤ j ∧ u = v) := by
  unfold extendAt at he
  split_ifs at he with hi hj hj
  · exact Or.inl ⟨hi, hj, he⟩
  · exact (hv (he ▸ ha i hi)).elim
  · exact (hu (he.symm ▸ hb j hj)).elim
  · exact Or.inr ⟨not_lt.mp hi, not_lt.mp hj, he⟩

private lemma carrier_next (L M : V) (k : ℕ) : carrier L M (k+1) = carrier M L k := by
  unfold carrier
  split_ifs <;> first | rfl | omega

private lemma snoc_track {r : Route V} {k : ℕ} (hr : Track G d L M P r k)
    (H : CellStep G d (carrier L M k) (carrier M L k) (P.turn k) (r.p k) y t c)
    (hne : y ≠ c) (hfresh : ∀ v ∈ ({y,t,c} : Finset V), v ∉ r.support k ∧ v ≠ L ∧ v ≠ M)
    (hgain : d (r.support k ∪ {y,t,c}) = d (r.support k) + (P.turn k).gain +
      (d {y} - d {r.p k})/2) :
    Track G d L M P (snoc r k y t c) (k+1) := by
  let s := snoc r k y t c
  have hstart : s.p 0 = r.p 0 := by simp [s, snoc, extendAt]
  have hend : s.p (k+1) = y := by simp [s, snoc, extendAt]
  have step (i : ℕ) (hi : i < k+1) :
      CellStep G d (carrier L M i) (carrier M L i) (P.turn i)
        (s.p i) (s.p (i+1)) (s.t i) (s.c i) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · simpa [s, snoc, extendAt, hi, h] using hr.step i h
    · simpa [s, snoc, extendAt] using H
  change Track G d L M P s (k+1)
  refine ⟨?_, ?_, ?_, step, ?_⟩
  · have hp (i : ℕ) (hi : i < k+1) : r.p i ∈ r.support k :=
      mem_union_left _ (r.p_mem (Nat.le_of_lt_succ hi))
    have ht (i : ℕ) (hi : i < k) : r.t i ∈ r.support k := mem_union_left _ (r.t_mem hi)
    have hc (i : ℕ) (hi : i < k) : r.c i ∈ r.support k := mem_union_right _ (r.c_mem hi)
    have ny := (hfresh y (by simp)).1
    have nt := (hfresh t (by simp)).1
    have nc := (hfresh c (by simp)).1
    constructor
    · intro i hi
      rcases Nat.le_or_eq_of_le_add_one hi with hl | rfl
      · exact (step i (Nat.lt_succ_of_le hl)).onL
      · rw [carrier_next]
        exact (step k (Nat.lt_succ_self _)).onM
    · exact fun i hi => (step i hi).tx
    · exact fun i hi => (step i hi).ty
    · exact fun i hi => (step i hi).tc
    · intro i j hi hj he
      rcases extendAt_eq hp hp ny ny he with ⟨a,b,e⟩ | ⟨a,b,_⟩
      · exact hr.neat.pp i j (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ b) e
      · omega
    · intro i j hi hj he
      rcases extendAt_eq ht ht nt nt he with ⟨a,b,e⟩ | ⟨a,b,_⟩
      · exact hr.neat.tt i j a b e
      · omega
    · intro i j hi hj he
      rcases extendAt_eq hc hc nc nc he with ⟨a,b,e⟩ | ⟨a,b,_⟩
      · exact hr.neat.cc i j a b e
      · omega
    · intro i j _ _ he
      rcases extendAt_eq hp ht ny nt he with ⟨a,b,e⟩ | ⟨_,_,e⟩
      · exact hr.neat.pt i j (Nat.le_of_lt_succ a) b e
      · exact H.ty.ne e.symm
    · intro i j _ _ he
      rcases extendAt_eq hp hc ny nc he with ⟨a,b,e⟩ | ⟨_,_,e⟩
      · exact hr.neat.pc i j (Nat.le_of_lt_succ a) b e
      · exact hne e
    · intro i j _ _ he
      rcases extendAt_eq ht hc nt nc he with ⟨a,b,e⟩ | ⟨_,_,e⟩
      · exact hr.neat.tc i j a b e
      · exact H.tc.ne e
    · intro v hv
      rw [show s = snoc r k y t c from rfl, snoc_support] at hv
      rcases mem_union.mp hv with ho | hn
      · exact hr.neat.avoid v ho
      · exact (hfresh v hn).2
  · rw [hstart]
    exact hr.start
  · rw [hend, Profile.turn_succ]
    exact H.dy
  · rw [hstart, hend, show s = snoc r k y t c from rfl, snoc_support, hgain,
      hr.rank, Profile.turn_gain, Nat.cast_succ]
    ring

lemma grow_track (R : Room G d) (hz : d {L,M} = 0) (hw : P.Wide)
    (H : CellStep G d L M P x y t c) (k : ℕ) :
    ∃ r : Route V, Track G d L M P r k ∧ r.p 0 = x := by
  -- Keep a template for the next copy. After appending a step, use its reverse.
  suffices ∃ r : Route V, Track G d L M P r k ∧ r.p 0 = x ∧
      ∃ y t c, CellStep G d (carrier L M k) (carrier M L k) (P.turn k) (r.p k) y t c by
    obtain ⟨r, hr, hx, _⟩ := this
    exact ⟨r, hr, hx⟩
  induction k with
  | zero =>
    let r : Route V := ⟨fun _ => x, fun _ => t, fun _ => c⟩
    have hp : 0 < d {x} := by dcalc [H.dt, H.dtx, R.add1 x {t}, hw.ha]
    obtain ⟨hl, hm⟩ := off_carriers R.toIsDim hz hp
    have hn : r.Neat G L M 0 := by
      constructor <;> simp [r, carrier, H.onL, hl, hm]
    refine ⟨r, ⟨hn, H.dx, H.dx, ?_, ?_⟩, rfl, y, t, c, H⟩
    · intro i hi; omega
    · rw [Route.support_zero, Nat.cast_zero]; ring
  | succ k ih =>
    obtain ⟨r, hr, hx, y', t', c', H'⟩ := ih
    obtain ⟨y₁, t₁, c₁, H₁, hne, hfresh, hgain⟩ := copy_step R hz (hw.turned k) H'
      (r.support k) (mem_union_left _ (r.p_mem le_rfl))
    have hs := snoc_track hr H₁ hne hfresh hgain
    refine ⟨_, hs, ?_, r.p k, t₁, c₁, ?_⟩
    · simpa [snoc, extendAt] using hx
    · simpa [snoc, extendAt, carrier_next] using H₁.flip

end EP713
