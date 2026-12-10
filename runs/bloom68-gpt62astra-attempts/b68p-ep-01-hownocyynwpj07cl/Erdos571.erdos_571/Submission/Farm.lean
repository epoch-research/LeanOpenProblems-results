import Submission.Interfaces

/-! Extracting a rectangle of rich end pairs at a single second vertex. -/

open Finset SimpleGraph

namespace Erdos571.Work

/-- Keep the right vertices which see at least `d / (2*A*B)` left vertices.
The degrees of all the discarded vertices together account for at most half
of the required edge count. The estimates are cross-multiplied in `ℕ`. -/
private theorem farm_popular {W : Type*} (r : W → W → Prop) [DecidableRel r]
    (X Y : Finset W) {A B K d n : ℕ} (hB : 0 < B)
    (hX : X.card ≤ K*d) (hY : Y.card ≤ B*n)
    (hedges : d*n < A * ∑ w ∈ Y, (X.bipartiteBelow r w).card) :
    ∃ H ⊆ Y, n < (2*A*K)*H.card ∧
      ∀ w ∈ H, d ≤ (2*A*B)*(X.bipartiteBelow r w).card := by
  classical
  let F := 2*A*B
  let deg (w : W) := (X.bipartiteBelow r w).card
  let H := Y.filter fun w => d ≤ F * deg w
  have hH : H ⊆ Y := filter_subset ..
  have hlo : (∑ w ∈ Y \ H, F * deg w) ≤ B*n*d := calc
    _ ≤ ∑ _w ∈ Y \ H, d := by
      apply sum_le_sum
      intro w hw
      obtain ⟨hwY, hwH⟩ := mem_sdiff.mp hw
      exact (lt_of_not_ge (fun h => hwH (mem_filter.mpr ⟨hwY, h⟩))).le
    _ = (Y \ H).card * d := by simp
    _ ≤ B*n*d := Nat.mul_le_mul_right d ((card_le_card sdiff_subset).trans hY)
  have hhi : (∑ w ∈ H, F * deg w) ≤ H.card * (F * (K*d)) := calc
    _ ≤ ∑ _w ∈ H, F * (K*d) :=
      sum_le_sum fun _ _ => Nat.mul_le_mul_left _ ((card_filter_le ..).trans hX)
    _ = _ := by simp
  have htot : F * (∑ w ∈ Y, deg w) ≤ B*n*d + H.card * (F * (K*d)) := by
    rw [mul_sum, ← sum_sdiff hH]
    exact Nat.add_le_add hlo hhi
  have htwice : 2*(B*n*d) < F * (∑ w ∈ Y, deg w) := calc
    _ = (2*B)*(d*n) := by ac_rfl
    _ < (2*B)*(A * ∑ w ∈ Y, deg w) := Nat.mul_lt_mul_of_pos_left hedges (by positivity)
    _ = _ := by dsimp [F]; ac_rfl
  have hrest : B*n*d < H.card * (F * (K*d)) := by omega
  have hcard : n < (2*A*K)*H.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := B*d)
    calc
      (B*d)*n = B*n*d := by ac_rfl
      _ < _ := hrest
      _ = _ := by dsimp [F]; ac_rfl
  exact ⟨H, hH, hcard, fun w hw => (mem_filter.mp hw).2⟩

/-- If every member of `Y` sees many members of `X`, some member of `X`
sees a fixed fraction of `Y`. -/
private theorem farm_pick {W : Type*} (r : W → W → Prop) [DecidableRel r]
    (X Y : Finset W) {F K d : ℕ} (hd : 0 < d) (hX : X.card ≤ K*d)
    (hY : Y.Nonempty) (hdeg : ∀ w ∈ Y, d ≤ F*(X.bipartiteBelow r w).card) :
    ∃ u ∈ X, Y.card ≤ (F*K)*(Y.bipartiteAbove r u).card := by
  obtain ⟨w, hw⟩ := hY
  have hbelow := card_pos.mp (Nat.pos_of_mul_pos_left (hd.trans_le (hdeg w hw)))
  have hXne : X.Nonempty := hbelow.mono (filter_subset ..)
  have hsum : d*Y.card ≤ F * ∑ u ∈ X, (Y.bipartiteAbove r u).card := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
    calc
      d*Y.card = ∑ _w ∈ Y, d := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hdeg
  apply exists_le_of_sum_le hXne
  calc
    (∑ _u ∈ X, Y.card) = X.card * Y.card := by simp
    _ ≤ (K*d)*Y.card := Nat.mul_le_mul_right _ hX
    _ = K*(d*Y.card) := by rw [Nat.mul_assoc]
    _ ≤ K*(F * ∑ u ∈ X, (Y.bipartiteAbove r u).card) := Nat.mul_le_mul_left _ hsum
    _ = ∑ u ∈ X, (F*K)*(Y.bipartiteAbove r u).card := by rw [← mul_sum]; ac_rfl

/-- Successively choose fresh left vertices, retaining their common neighbors
on the right. Even after deleting `m` left vertices, each retained right
vertex still has at least `d / (2*F)` unused neighbors. -/
private theorem farm_common {W : Type*} (r : W → W → Prop) [DecidableRel r]
    (X Y : Finset W) {F K d : ℕ} (hd : 0 < d) (hX : X.card ≤ K*d)
    (hY : Y.Nonempty) (hdeg : ∀ w ∈ Y, d ≤ F*(X.bipartiteBelow r w).card)
    (m : ℕ) (hm : 2*F*m ≤ d) :
    ∃ S ⊆ X, ∃ T ⊆ Y, S.card = m ∧ Y.card ≤ (2*F*K)^m*T.card ∧
      ∀ u ∈ S, ∀ w ∈ T, r u w := by
  classical
  induction m with
  | zero => exact ⟨∅, empty_subset _, Y, Subset.rfl, rfl, by simp, by simp⟩
  | succ m ih =>
    have hbudget := (Nat.mul_le_mul_left (2*F) (Nat.le_succ m)).trans hm
    obtain ⟨S, hS, T, hT, hSm, hfrac, hrect⟩ := ih hbudget
    have hTne := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hY).trans_le hfrac))
    have hrem (w : W) : (X.bipartiteBelow r w).card ≤
        ((X \ S).bipartiteBelow r w).card + S.card := by
      have he : (X.bipartiteBelow r w) \ S = (X \ S).bipartiteBelow r w := by
        ext a; simp [and_right_comm, and_assoc, and_left_comm]
      rw [← he]; exact card_le_card_sdiff_add_card
    have hfree (w : W) (hw : w ∈ T) : d ≤ (2*F)*((X \ S).bipartiteBelow r w).card := by
      have hfull := hdeg w (hT hw)
      have hloss := Nat.mul_le_mul_left F (hrem w)
      rw [Nat.mul_add, hSm] at hloss
      rw [Nat.mul_assoc] at hbudget ⊢
      omega
    obtain ⟨u, hu, hkeep⟩ := farm_pick r (X \ S) T hd
      ((card_le_card sdiff_subset).trans hX) hTne hfree
    obtain ⟨huX, huS⟩ := mem_sdiff.mp hu
    refine ⟨insert u S, insert_subset huX hS, T.bipartiteAbove r u,
      (filter_subset ..).trans hT, by rw [card_insert_of_notMem huS, hSm], ?_, ?_⟩
    · calc
        Y.card ≤ (2*F*K)^m*T.card := hfrac
        _ ≤ (2*F*K)^m*((2*F*K)*(T.bipartiteAbove r u).card) := Nat.mul_le_mul_left _ hkeep
        _ = _ := by rw [pow_succ]; ac_rfl
    · intro x hx w hw
      obtain ⟨hwT, huw⟩ := (mem_bipartiteAbove r).mp hw
      rcases mem_insert.mp hx with rfl | hx
      · exact huw
      · exact hrect x hx w hwT

/-- The strict total-count hypothesis gives a large fiber even if nonemptiness
of the vertex type was not assumed separately. -/
private theorem farm_one_fiber {P W : Type*} [Fintype W] [DecidableEq W]
    (R : Finset P) (f : P → W) {n U : ℕ} (h : Fintype.card W * n < U*R.card) :
    ∃ v, n < U*(R.filter fun p => f p = v).card := by
  have hpartition : R.card = ∑ v, (R.filter fun p => f p = v).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hsum : (∑ _v : W, n) < ∑ v, U*(R.filter fun p => f p = v).card := by
    rw [← mul_sum, ← hpartition]; simpa using h
  obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt hsum
  exact ⟨v, hv⟩

/-- Count objects by last end, and within each such fiber by first end.
A single related pair can account for at most `L` objects. -/
private theorem farm_pair_count {P W : Type*} [DecidableEq W]
    (S : Finset P) (first last : P → W) (X Y : Finset W) (r : W → W → Prop) [DecidableRel r]
    (hmap : ∀ p ∈ S, first p ∈ X ∧ last p ∈ Y ∧ r (first p) (last p))
    {L : ℕ} (hL : ∀ u w, (S.filter fun p => first p = u ∧ last p = w).card ≤ L) :
    S.card ≤ L * ∑ w ∈ Y, (X.bipartiteBelow r w).card := by
  have hlast (w : W) : (S.filter fun p => last p = w).card ≤ L*(X.bipartiteBelow r w).card := by
    apply card_le_mul_card_image_of_maps_to (f := first)
    · intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.mp hp
      obtain ⟨hx, _, hr⟩ := hmap p hpS
      exact (mem_bipartiteBelow r).mpr ⟨hx, he ▸ hr⟩
    · intro u _
      refine (card_le_card ?_).trans (hL u w)
      intro p hp
      obtain ⟨hpw, hu⟩ := mem_filter.mp hp
      obtain ⟨hpS, hw⟩ := mem_filter.mp hpw
      exact mem_filter.mpr ⟨hpS, hu, hw⟩
  calc
    S.card = ∑ w ∈ Y, (S.filter fun p => last p = w).card :=
      card_eq_sum_card_fiberwise fun p hp => (hmap p hp).2.1
    _ ≤ ∑ w ∈ Y, L*(X.bipartiteBelow r w).card := sum_le_sum fun w _ => hlast w
    _ = _ := (mul_sum ..).symm

private theorem farm_ends_ne {W : Type} {G : SimpleGraph W} {j : ℕ} {p : Word W j}
    (hj : 0 < j) (hp : Route G p) : firstV p ≠ lastV p := by
  intro he
  have hij : (0 : Fin (j+1)) = Fin.last j := hp.1 he
  have hval := congrArg Fin.val hij
  change 0 = j at hval
  omega

/-- Pinning the length-zero slice at the start bounds the number of tails. -/
private theorem farm_routes_from (hc : PathCountsLaw) {W : Type} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (i : ℕ) (v : W) :
    (routesWith G i (fun p => firstV p = v)).card ≤ D^i := by
  have h (p : Word W i) : slice p 0 0 (by omega) = (fun _ => v) ↔ firstV p = v := by
    constructor
    · intro he; exact congrFun he 0
    · intro he
      funext k
      have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst k; exact he
  simpa only [h, Nat.sub_zero] using ((hc W G).2 D hD).1 i 0 0 (by omega) (fun _ => v)

/-- Many paths with rich ends yield a complete rectangle of rich pairs whose
first vertices are all adjacent to a single vertex. -/
theorem farm (hc : PathCountsLaw) : FarmLaw := by
  classical
  intro j K L U M hj hK hL hU hM
  cases j with
  | zero => omega
  | succ i =>
    have hi : 0 < i := by omega
    let A := U*L
    let B := K^i
    let F := 2*A*B
    refine ⟨(2*A*K)*(2*F*K)^M, 2*F*M + 1, by dsimp [F, B, A]; positivity, ?_⟩
    intro W _ G _ d T S hd hD hS htails hrich
    have hdpos : 0 < d := by omega
    let R := richPaths S T
    let second (p : Word W (i+1)) := p (0 : Fin (i+1)).succ
    obtain ⟨v, hv⟩ := farm_one_fiber R second hrich
    let P := R.filter fun p => second p = v
    have hP (p : Word W (i+1)) (hp : p ∈ P) :
        p ∈ S ∧ second p = v ∧ T < (endsAt S (firstV p) (lastV p)).card := by
      obtain ⟨hpR, hpv⟩ := mem_filter.mp hp
      obtain ⟨hpS, hpr⟩ := mem_filter.mp hpR
      exact ⟨hpS, hpv, hpr⟩
    let X := G.neighborFinset v
    let tails := routesWith G i (fun q => firstV q = v)
    let Y := tails.image lastV
    have hX : X.card ≤ K*d := hD v
    have hY : Y.card ≤ B*d^i := calc
      Y.card ≤ tails.card := card_image_le
      _ ≤ (K*d)^i := farm_routes_from hc G hD i v
      _ = _ := mul_pow ..
    have hvY : v ∉ Y := by
      intro h
      obtain ⟨q, hq, hlast⟩ := mem_image.mp h
      obtain ⟨hr, hfirst⟩ := (mem_routesWith ..).mp hq
      exact farm_ends_ne hi hr (hfirst.trans hlast.symm)
    -- Recording endpoint inequality makes a complete rectangle automatically disjoint.
    let r (u w : W) := u ≠ w ∧ T < (endsAt S u w).card
    have hmap (p : Word W (i+1)) (hp : p ∈ P) :
        firstV p ∈ X ∧ lastV p ∈ Y ∧ r (firstV p) (lastV p) := by
      obtain ⟨hpS, hpv, hpr⟩ := hP p hp
      have hr := hS p hpS
      have ha : G.Adj (firstV p) (second p) := hr.2 (0 : Fin (i+1))
      rw [hpv] at ha
      have htail : Route G (Fin.tail p) := ⟨hr.1.comp (Fin.succ_injective _), fun k => hr.2 k.succ⟩
      refine ⟨(G.mem_neighborFinset ..).mpr ha.symm, ?_, farm_ends_ne (by omega) hr, hpr⟩
      exact mem_image.mpr ⟨Fin.tail p, (mem_routesWith ..).mpr ⟨htail, hpv⟩, rfl⟩
    have hmul (u w : W) : (P.filter fun p => firstV p = u ∧ lastV p = w).card ≤ L := by
      refine (card_le_card ?_).trans (htails u v w (by omega))
      intro p hp
      obtain ⟨hpP, hpu, hpw⟩ := mem_filter.mp hp
      obtain ⟨hpS, hpv, _⟩ := hP p hpP
      exact mem_filter.mpr ⟨hpS, hpu, hpv, hpw⟩
    have hcount := farm_pair_count P firstV lastV X Y r hmap hmul
    have hedges : d*d^i < A * ∑ w ∈ Y, (X.bipartiteBelow r w).card := calc
      d*d^i = d^(i+1) := (pow_succ' ..).symm
      _ < U*P.card := hv
      _ ≤ U*(L * ∑ w ∈ Y, (X.bipartiteBelow r w).card) := Nat.mul_le_mul_left _ hcount
      _ = _ := (Nat.mul_assoc ..).symm
    obtain ⟨H, hHY, hH, hdeg⟩ := farm_popular r X Y (B := B) (by dsimp [B]; positivity) hX hY hedges
    have hHne := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hH))
    obtain ⟨X₀, hX₀, Y₀, hY₀, hM₀, hfrac, hrect⟩ :=
      farm_common r X H (F := F) hdpos hX hHne hdeg M (by omega)
    refine ⟨v, X₀, Y₀, hM₀.ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change d^i ≤ ((2*A*K)*(2*F*K)^M)*Y₀.card
      rw [Nat.mul_assoc]
      exact hH.le.trans (Nat.mul_le_mul_left _ hfrac)
    · apply Finset.disjoint_left.mpr
      intro u huX huY
      exact (hrect u huX u huY).1 rfl
    · exact fun hx => G.notMem_neighborFinset_self v (hX₀ hx)
    · exact fun hy => hvY (hHY (hY₀ hy))
    · intro u hu; exact (G.mem_neighborFinset ..).mp (hX₀ hu)
    · intro u hu w hw; exact (hrect u hu w hw).2

end Erdos571.Work
