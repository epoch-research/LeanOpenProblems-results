import Submission.HeavyDefs

/-! Abundance of first neighbors with a supply of arms, obtained from rich pairs. -/

namespace Erdos571.Lift

open Finset

namespace FanCenters

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private theorem mem_candidates {Y F : Finset V} {j : ℕ} {x : V} {p : Row V j} :
    p ∈ candidates G Y F j x ↔
      Row.isPath G p ∧ p.first = x ∧ p.last ∈ Y ∧ Disjoint p.verts F := by
  classical
  simp [candidates, Row.paths]

omit [Fintype V] in
private theorem mem_verts {j : ℕ} (p : Row V j) (s : Fin (j+1)) : p s ∈ p.verts := by
  classical
  exact mem_image_of_mem p (mem_univ s)

private theorem first_not_mem {Y F : Finset V} {j : ℕ} {x : V} {p : Row V j}
    (hp : p ∈ candidates G Y F j x) : x ∉ F := by
  obtain ⟨_, hfirst, _, hdis⟩ := mem_candidates.mp hp
  subst x
  exact disjoint_left.mp hdis (mem_verts p 0)

omit [Fintype V] in
/-- If neither end is forbidden, any forbidden vertex on a path is internal. -/
private theorem inner_of_verts {j : ℕ} {p : Row V j} {w : V}
    (hw : w ∈ p.verts) (h₀ : w ≠ p.first) (h₁ : w ≠ p.last) : w ∈ p.inner := by
  classical
  obtain ⟨t, _, rfl⟩ := mem_image.mp hw
  apply mem_image_of_mem p
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_⟩
  · by_contra! h
    exact h₀ (congrArg p (Fin.ext (by simp only [Fin.val_zero]; omega)))
  · by_contra! h
    exact h₁ (congrArg p (Fin.ext (by simp [Fin.last]; omega)))

/-- At most `F.card` of the packed paths to a fixed allowed tip are lost. -/
private theorem rich_avoiding {F : Finset V} {j L : ℕ} {x y : V}
    (hx : x ∉ F) (hy : y ∉ F) (h : Rich G j L x y) :
    L - F.card ≤ (candidates G {y} F j x).card := by
  classical
  obtain ⟨R, hcard, hpaths, hpack⟩ := h
  let hit (w : V) := R.filter fun p => w ∈ p.inner
  have hone (w : V) : (hit w).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpR, hwp⟩ := mem_filter.mp hp
    obtain ⟨hqR, hwq⟩ := mem_filter.mp hq
    by_contra hpq
    exact disjoint_left.mp (hpack p hpR q hqR hpq) hwp hwq
  let bad := F.biUnion hit
  have hbad : bad.card ≤ F.card := by
    calc bad.card ≤ F.card * 1 := card_biUnion_le_card_mul _ _ _ (fun w _ => hone w)
         _ = _ := by simp
  have hgood : R \ bad ⊆ candidates G {y} F j x := by
    intro p hp
    obtain ⟨hpR, hpbad⟩ := mem_sdiff.mp hp
    obtain ⟨hpath, hpfirst, hplast⟩ := hpaths p hpR
    refine mem_candidates.mpr ⟨hpath, hpfirst, by simp [hplast], disjoint_left.mpr ?_⟩
    intro w hw hwF
    apply hpbad
    refine mem_biUnion.mpr ⟨w, hwF, mem_filter.mpr ⟨hpR, inner_of_verts hw ?_ ?_⟩⟩
    · intro he
      exact hx ((he.trans hpfirst) ▸ hwF)
    · intro he
      exact hy ((he.trans hplast) ▸ hwF)
  have hsplit : R.card ≤ (R \ bad).card + bad.card := card_le_card_sdiff_add_card
  have := card_le_card hgood
  omega

open Classical in
/-- Sum the surviving paths over distinct tips. -/
private theorem rich_avoiding_total {Y F : Finset V} {j L : ℕ} {x : V}
    (hx : x ∉ F) (h : ∀ y ∈ Y, Rich G j L x y) :
    (Y \ F).card * (L - F.card) ≤ (candidates G Y F j x).card := by
  classical
  let A (y : V) := candidates G {y} F j x
  have hd : (↑(Y \ F) : Set V).PairwiseDisjoint A := by
    intro y hy z hz hyz
    apply disjoint_left.mpr
    intro p hp hq
    have hp' : p.last = y := mem_singleton.mp (mem_candidates.mp hp).2.2.1
    have hq' : p.last = z := mem_singleton.mp (mem_candidates.mp hq).2.2.1
    exact hyz (hp'.symm.trans hq')
  have hsub : (Y \ F).biUnion A ⊆ candidates G Y F j x := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := mem_biUnion.mp hp
    obtain ⟨hpath, hfirst, hlast, hdis⟩ := mem_candidates.mp hpy
    exact mem_candidates.mpr ⟨hpath, hfirst, (mem_singleton.mp hlast).symm ▸ (mem_sdiff.mp hy).1, hdis⟩
  calc
    (Y \ F).card * (L - F.card) = ∑ _y ∈ Y \ F, (L - F.card) := by simp
    _ ≤ ∑ y ∈ Y \ F, (A y).card := sum_le_sum fun y hy =>
      rich_avoiding hx (mem_sdiff.mp hy).2 (h y (mem_sdiff.mp hy).1)
    _ = ((Y \ F).biUnion A).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub

/-- Delete the first vertex of a row. On rows with prescribed first vertex
this is injective, and on paths the remaining row also avoids that vertex. -/
private def dropHead {n : ℕ} (p : Row V (n+1)) : Row V n := fun k => p k.succ

open Classical in
private theorem dropHead_mem {Y F : Finset V} {n : ℕ} {z : V} {p : Row V (n+1)}
    (hp : p ∈ candidates G Y F (n+1) z) :
    G.Adj z (dropHead p).first ∧
      dropHead p ∈ candidates G Y (insert z F) n (dropHead p).first := by
  classical
  obtain ⟨hpath, hfirst, hlast, hdis⟩ := mem_candidates.mp hp
  subst z
  refine ⟨hpath.1 0, mem_candidates.mpr ⟨⟨fun k => hpath.1 k.succ,
    fun a b hab => Fin.succ_inj.mp (hpath.2 hab)⟩, rfl, hlast, disjoint_left.mpr ?_⟩⟩
  intro w hw hforb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hw
  rcases mem_insert.mp hforb with he | hF
  · exact k.succ_ne_zero (hpath.2 he)
  · exact disjoint_left.mp hdis (mem_verts p k.succ) hF

variable [DecidableRel G.Adj]

open Classical in
/-- Bound paths out of a fixed start by counting their tails at its neighbors. -/
private theorem candidates_succ_le (Y F : Finset V) (n : ℕ) (z : V) :
    (candidates G Y F (n+1) z).card ≤
      ∑ v ∈ G.neighborFinset z, (candidates G Y (insert z F) n v).card := by
  classical
  let A (v : V) := candidates G Y (insert z F) n v
  calc
    _ ≤ ((G.neighborFinset z).biUnion A).card := by
      apply card_le_card_of_injOn dropHead
      · intro p hp
        obtain ⟨hadj, htail⟩ := dropHead_mem hp
        exact mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj, htail⟩
      · intro p hp q hq he
        funext k
        refine Fin.cases ?_ (fun t => congrFun he t) k
        exact (mem_candidates.mp hp).2.1.trans (mem_candidates.mp hq).2.1.symm
    _ ≤ _ := card_biUnion_le

private theorem candidates_bound (δ : ℕ) (hmax : ∀ v, G.degree v ≤ δ)
    (Y : Finset V) (n : ℕ) (F : Finset V) (z : V) : (candidates G Y F n z).card ≤ δ^n := by
  classical
  induction n generalizing F z with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro p hp q hq
    funext k
    rw [Fin.eq_zero k]
    exact (mem_candidates.mp hp).2.1.trans (mem_candidates.mp hq).2.1.symm
  | succ n ih =>
    calc
      _ ≤ _ := candidates_succ_le Y F n z
      _ ≤ ∑ _v ∈ G.neighborFinset z, δ^n := sum_le_sum fun v _ => ih _ v
      _ = (G.neighborFinset z).card * δ^n := by simp
      _ ≤ δ * δ^n := Nat.mul_le_mul_right _ (hmax z)
      _ = δ^(n+1) := (pow_succ' _ _).symm

omit [DecidableRel G.Adj] in
private theorem candidates_weaken {Y F F' : Finset V} {n : ℕ} {v : V} (hF : F ⊆ F') :
    candidates G Y F' n v ⊆ candidates G Y F n v := by
  intro p hp
  obtain ⟨hpath, hfirst, hlast, hdis⟩ := mem_candidates.mp hp
  exact mem_candidates.mpr ⟨hpath, hfirst, hlast, hdis.mono_right hF⟩

open Classical in
omit [DecidableRel G.Adj] in
private theorem supply_of_many {Y F : Finset V} {i δ B : ℕ} {z v : V} (hv : G.Adj z v)
    (h : (if i=0 then 0 else B*δ^(i-1)) < (candidates G Y (insert z F) i v).card) :
    Supply G Y F i δ B z v := by
  classical
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  refine ⟨hv, fun hvF => first_not_mem hp (mem_insert_of_mem hvF), ?_, ?_⟩
  · intro hi
    subst i
    rw [← (mem_candidates.mp hp).2.1]
    exact (mem_candidates.mp hp).2.2.1
  · intro hi
    simpa only [if_neg (Nat.ne_of_gt hi)] using h

/-- In the final branching step, low-supply neighbors cost at most `B * δ^i`
in total, and each remaining neighbor costs at most `δ^i`. -/
private theorem centers_at_last {Y F : Finset V} {m i δ B : ℕ} {z : V}
    (hmax : ∀ v, G.degree v ≤ δ)
    (hc : (m+B)*δ^i < (candidates G Y F (i+1) z).card) :
    ∃ S : Finset V, m ≤ S.card ∧ ∀ v ∈ S, Supply G Y F i δ B z v := by
  classical
  let A := G.neighborFinset z
  let S := A.filter (Supply G Y F i δ B z)
  refine ⟨S, ?_, fun v hv => (mem_filter.mp hv).2⟩
  by_contra! hsmall
  let low := if i=0 then 0 else B*δ^(i-1)
  have hlow : δ*low ≤ B*δ^i := by
    cases i with
    | zero => simp [low]
    | succ i => simp [low, pow_succ, Nat.mul_comm, Nat.mul_left_comm]
  have hper (v : V) (hv : v ∈ A) : (candidates G Y (insert z F) i v).card ≤
      (if Supply G Y F i δ B z v then δ^i else 0) + low := by
    by_cases hs : Supply G Y F i δ B z v
    · simp only [if_pos hs]
      exact (candidates_bound δ hmax Y i _ v).trans (Nat.le_add_right _ _)
    · simp only [if_neg hs, zero_add]
      by_contra! hmany
      exact hs (supply_of_many ((G.mem_neighborFinset z v).mp hv) hmany)
  apply hc.not_ge
  calc
    _ ≤ ∑ v ∈ A, (candidates G Y (insert z F) i v).card := candidates_succ_le Y F i z
    _ ≤ ∑ v ∈ A, ((if Supply G Y F i δ B z v then δ^i else 0) + low) := sum_le_sum hper
    _ = S.card * δ^i + A.card * low := by
      rw [sum_add_distrib, ← sum_filter]
      simp [S]
    _ ≤ m*δ^i + δ*low := Nat.add_le_add (Nat.mul_le_mul_right _ hsmall.le)
      (Nat.mul_le_mul_right _ (hmax z))
    _ ≤ m*δ^i + B*δ^i := Nat.add_le_add_left hlow _
    _ = (m+B)*δ^i := (Nat.add_mul _ _ _).symm

/-- Pigeonhole one prefix edge at a time until there are `i+1` steps left. -/
private theorem descend {Y F : Finset V} {m i δ B : ℕ} (hmax : ∀ v, G.degree v ≤ δ)
    (k : ℕ) (z : V)
    (hc : (m+B)*δ^(i+k) < (candidates G Y F (i+1+k) z).card) :
    ∃ z' : V, z' ∉ F ∧ ∃ S : Finset V, m ≤ S.card ∧ ∀ v ∈ S, Supply G Y F i δ B z' v := by
  classical
  induction k generalizing z with
  | zero =>
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_lt_of_lt hc)
    exact ⟨z, first_not_mem hp, centers_at_last hmax hc⟩
  | succ k ih =>
    have hex : ∃ v ∈ G.neighborFinset z,
        (m+B)*δ^(i+k) < (candidates G Y (insert z F) (i+1+k) v).card := by
      by_contra! hle
      apply hc.not_ge
      calc
        _ ≤ _ := candidates_succ_le Y F (i+1+k) z
        _ ≤ ∑ _v ∈ G.neighborFinset z, (m+B)*δ^(i+k) := sum_le_sum hle
        _ = (G.neighborFinset z).card * ((m+B)*δ^(i+k)) := by simp
        _ ≤ δ*((m+B)*δ^(i+k)) := Nat.mul_le_mul_right _ (hmax z)
        _ = (m+B)*δ^(i+(k+1)) := by rw [← Nat.add_assoc, pow_succ]; ac_rfl
    obtain ⟨v, _, hv⟩ := hex
    apply ih v
    exact hv.trans_le (card_le_card (candidates_weaken (subset_insert z F)))

end FanCenters

/-- Abundance of centers for a fan: locate an allowed apex with `m` distinct
neighbors, each admitting a supply of length-`i` arms to the rich endpoint set. -/
theorem fan_centers (m i j N C B : ℕ) (hij : i < j) (hj : 2 ≤ j) :
    ∃ L₀ d₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (δ L : ℕ) (Y F : Finset V) (x : V),
      L₀ ≤ L → d₀ ≤ δ → (∀ v, G.degree v ≤ δ) → F.card ≤ N → x ∉ F →
      δ^(j-1) ≤ C*Y.card → (∀ y ∈ Y, Rich G j L x y) →
      ∃ z : V, z ∉ F ∧ ∃ S : Finset V, m ≤ S.card ∧ ∀ v ∈ S, Supply G Y F i δ B z v := by
  classical
  let K := m+B
  refine ⟨N + 2*C*(K+1), C*(2*N)+1, ?_⟩
  intro V _ G _ δ L Y F x hL hδ hmax hF hx hY hrich
  have hpow : δ ≤ δ^(j-1) := Nat.le_self_pow (by omega) _
  have hbig : 2*N ≤ Y.card := by
    by_contra! hlt
    have := Nat.mul_le_mul_left C hlt.le
    omega
  have hhalf : Y.card ≤ 2*(Y \ F).card := by
    have := card_le_card_sdiff_add_card (s := Y) (t := F)
    omega
  have hpaths : K*δ^(j-1) < (candidates G Y F j x).card := calc
    K*δ^(j-1) < (K+1)*δ^(j-1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) (by omega)
    _ ≤ (K+1)*(C*Y.card) := Nat.mul_le_mul_left _ hY
    _ ≤ (K+1)*(C*(2*(Y \ F).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhalf)
    _ = (Y \ F).card*(2*C*(K+1)) := by ac_rfl
    _ ≤ (Y \ F).card*(L-F.card) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (candidates G Y F j x).card := FanCenters.rich_avoiding_total hx hrich
  let k := j-(i+1)
  apply FanCenters.descend hmax k x
  rw [show i+1+k=j by dsimp [k]; omega, show i+k=j-1 by dsimp [k]; omega]
  exact hpaths

end Erdos571.Lift
