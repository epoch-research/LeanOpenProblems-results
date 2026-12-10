import Submission.Interfaces

/-! Counting long simple paths after excluding rich contiguous subpaths. -/

open Finset SimpleGraph

namespace Erdos571.Work

variable {W : Type} {G : SimpleGraph W}

/-- The obstruction family, indexed by the length of the rich path. -/
private abbrev Obstructions (W : Type) := (l : ℕ) → Finset (Word W l)

/-- A word passes level `k` if it contains no obstruction of positive length at most `k`. -/
private def Pass (R : Obstructions W) (k : ℕ) {j : ℕ} (p : Word W j) : Prop :=
  ∀ b l (h : b+l ≤ j), 0 < l → l ≤ k → slice p b l h ∉ R l

private noncomputable def kept [Fintype W] (G : SimpleGraph W) (R : Obstructions W)
    (k j : ℕ) := routesWith G j (Pass R k)

private theorem mem_kept [Fintype W] {R : Obstructions W} {k j : ℕ} {p : Word W j} :
    p ∈ kept G R k j ↔ Route G p ∧ Pass R k p := mem_routesWith ..

private theorem mem_ends_light {j : ℕ} {S : Finset (Word W j)} {u w : W} {p : Word W j} :
    p ∈ endsAt S u w ↔ p ∈ S ∧ firstV p = u ∧ lastV p = w := by
  classical exact mem_filter

private def EndBound [Fintype W] (G : SimpleGraph W) (R : Obstructions W) (k L : ℕ) : Prop :=
  ∀ l, 0 < l → l ≤ k → ∀ u w : W, (endsAt (kept G R k l) u w).card ≤ L

private theorem light_slice_route {j : ℕ} {p : Word W j} (hp : Route G p)
    {b l : ℕ} (h : b+l ≤ j) : Route G (slice p b l h) := by
  constructor
  · intro i i' he
    have hv := congrArg Fin.val (hp.1 he)
    change b + i.val = b + i'.val at hv
    exact Fin.ext (by omega)
  · intro i
    exact hp.2 ⟨b+i.val, by omega⟩

private theorem light_slice_whole {j : ℕ} (p : Word W j) : slice p 0 j (by omega) = p := by
  funext i
  exact congrArg p (Fin.ext (Nat.zero_add _))

private theorem kept_slice [Fintype W] {R : Obstructions W} {k j : ℕ} {p : Word W j}
    (hp : p ∈ kept G R k j) {b l : ℕ} (h : b+l ≤ j) : slice p b l h ∈ kept G R k l := by
  obtain ⟨hr, hg⟩ := mem_kept.mp hp
  refine mem_kept.mpr ⟨light_slice_route hr _, ?_⟩
  intro a t ht hpos hle
  have he : slice (slice p b l h) a t ht = slice p (b+a) t (by omega) := by
    funext i
    exact congrArg p (Fin.ext (Nat.add_assoc ..).symm)
  rw [he]
  exact hg _ _ _ hpos hle

/-- Equality of the slices gives equality at every position of their common interval. -/
private theorem eq_on_cut {j b l : ℕ} (h : b+l ≤ j) {p q : Word W j}
    (he : slice p b l h = slice q b l h) (i : Fin (j+1)) (hlo : b ≤ i.val) (hhi : i.val ≤ b+l) :
    p i = q i := by
  let t : Fin (l+1) := ⟨i.val-b, by omega⟩
  have ht : b+t.val = i.val := by dsimp [t]; omega
  calc
    p i = slice p b l h t := congrArg p (Fin.ext ht.symm)
    _ = slice q b l h t := congrFun he t
    _ = q i := congrArg q (Fin.ext ht)

/-- If all positions except possibly the two ends are in the cut, the cut and the
ends determine the word. -/
private theorem eq_of_cut_ends {j b l : ℕ} (h : b+l ≤ j) (hb : b ≤ 1) (hl : j ≤ b+l+1)
    {p q : Word W j} (he : slice p b l h = slice q b l h)
    (hf : firstV p = firstV q) (ht : lastV p = lastV q) : p = q := by
  funext i
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    rw [e]; exact hf
  by_cases hi' : i.val = j
  · have e : i = Fin.last j := Fin.ext hi'
    rw [e]; exact ht
  exact eq_on_cut h he i (by omega) (by omega)

/-- At a prescribed second vertex, dropping the first vertex embeds the family
in a single bounded end fiber. -/
private theorem light_tails [Fintype W] {k L j : ℕ} {R : Obstructions W}
    (hB : EndBound G R k L) (hj : 2 ≤ j) (hk : j-1 ≤ k) (u v w : W) (hpos : 0 < j) :
    (tailsAt (kept G R k j) u v w hpos).card ≤ L := by
  classical
  let cut (p : Word W j) := slice p 1 (j-1) (by omega)
  refine (card_le_card_of_injOn (t := endsAt (kept G R k (j-1)) v w) cut ?_ ?_).trans
    (hB (j-1) (by omega) hk v w)
  · intro p hp
    obtain ⟨hp, _, hv, hw⟩ := mem_filter.mp hp
    exact mem_ends_light.mpr ⟨kept_slice hp _, hv, (congrArg p (Fin.ext (show 1+(j-1) = j by omega))).trans hw⟩
  · intro p hp q hq he
    obtain ⟨_, hp1, _, hp2⟩ := mem_filter.mp hp
    obtain ⟨_, hq1, _, hq2⟩ := mem_filter.mp hq
    exact eq_of_cut_ends (by omega : 1+(j-1) ≤ j) le_rfl (by omega) he
      (hp1.trans hq1.symm) (hp2.trans hq2.symm)

/-- Pinning an interior position splits the path into two independently bounded end fibers. -/
private theorem light_hit [Fintype W] {R : Obstructions W} {k L j : ℕ}
    (hB : EndBound G R k L) (u v w : W) (i : Fin (j+1)) (h0 : 0 < i.val) (hj : i.val < j)
    (hpre : i.val ≤ k) (hsuf : j-i.val ≤ k) :
    (hitAt (kept G R k j) u v w i).card ≤ L^2 := by
  classical
  let pre (p : Word W j) := slice p 0 i.val (by omega)
  let suf (p : Word W j) := slice p i.val (j-i.val) (by omega)
  let A := endsAt (kept G R k i.val) u v
  let B := endsAt (kept G R k (j-i.val)) v w
  calc
    _ ≤ (A ×ˢ B).card := by
      apply card_le_card_of_injOn (fun p => (pre p, suf p))
      · intro p hp
        obtain ⟨hp, hv⟩ := mem_filter.mp hp
        obtain ⟨hp, hu, hw⟩ := mem_ends_light.mp hp
        apply mem_product.mpr
        refine ⟨mem_ends_light.mpr ⟨kept_slice hp (by omega : 0+i.val ≤ j), hu, ?_⟩,
          mem_ends_light.mpr ⟨kept_slice hp (by omega : i.val+(j-i.val) ≤ j), hv, ?_⟩⟩
        · exact (congrArg p (Fin.ext (Nat.zero_add i.val))).trans hv
        · exact (congrArg p (Fin.ext (show i.val+(j-i.val) = j by omega))).trans hw
      · intro p _ q _ he
        have heq := Prod.mk.inj he
        funext t
        by_cases ht : t.val ≤ i.val
        · exact eq_on_cut (b := 0) (l := i.val) (by omega) heq.1 t (by omega) (by omega)
        · exact eq_on_cut (b := i.val) (l := j-i.val) (by omega) heq.2 t (by omega) (by omega)
    _ = A.card * B.card := card_product ..
    _ ≤ L * L := Nat.mul_le_mul (hB _ h0 hpre u v) (hB _ (by omega) hsuf v w)
    _ = L^2 := (pow_two L).symm

/-- Uniform choices through level `r+1`.  The new obstructions are exactly the rich
paths among those passing the preceding level, so all shorter slices of each admissible
path already pass.  No bound at the new level enters its own choice of threshold. -/
private theorem light_levels (hh : HeavyLaw) (J : Scheme) (m K U : ℕ) (hK : 0 < K) (hU : 0 < U)
    (r : ℕ) (hr : r ≤ m) :
    ∃ L d₀ : ℕ, 0 < L ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (d : ℕ), d₀ ≤ d → (aug J m).Free G → (∀ v, G.degree v ≤ K*d) →
      ∃ R : Obstructions W, (∀ l, 0 < l → l ≤ r+1 → U * (R l).card ≤ Fintype.card W * d^l) ∧
        EndBound G R (r+1) L := by
  classical
  induction r with
  | zero =>
    refine ⟨1, 0, by decide, ?_⟩
    intro W _ G _ d _ _ _
    refine ⟨fun _ => ∅, by simp, ?_⟩
    intro l h0 hl u w
    obtain rfl : l = 1 := by omega
    apply card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨_, hp1, hp2⟩ := mem_ends_light.mp hp
    obtain ⟨_, hq1, hq2⟩ := mem_ends_light.mp hq
    funext i
    fin_cases i
    · exact hp1.trans hq1.symm
    · exact hp2.trans hq2.symm
  | succ r ih =>
    obtain ⟨L, dprev, hL, prev⟩ := ih (by omega)
    obtain ⟨T, dnew, _, heavy⟩ := hh J m (r+2) K L U (by omega) (by omega) hK hL hU
    refine ⟨max L T, max dprev dnew, hL.trans_le (le_max_left ..), ?_⟩
    intro W _ G _ d hd hfree hdeg
    obtain ⟨R, hR, hB⟩ := prev W G d ((le_max_left ..).trans hd) hfree hdeg
    let S := kept G R (r+1) (r+2)
    have hrich := heavy W G d S ((le_max_right ..).trans hd) hfree hdeg
      (fun _ hp => (mem_kept.mp hp).1)
      (fun u v w hj => light_tails hB (by omega) (by omega) u v w hj)
      (fun u v w i hi hj => light_hit hB u v w i hi hj (by omega) (by omega))
    let R' := Function.update R (r+2) (richPaths S T)
    have hnew : R' (r+2) = richPaths S T := Function.update_self ..
    have hsame (l : ℕ) (hl : l ≤ r+1) : R' l = R l := Function.update_of_ne (by omega) ..
    have sub (j : ℕ) : kept G R' (r+2) j ⊆ kept G R (r+1) j := by
      intro p hp
      obtain ⟨hp, ha⟩ := mem_kept.mp hp
      refine mem_kept.mpr ⟨hp, ?_⟩
      intro b l h hpos hl
      rw [← hsame l hl]
      exact ha b l h hpos (by omega)
    have subEnds (j : ℕ) (u w : W) :
        endsAt (kept G R' (r+2) j) u w ⊆ endsAt (kept G R (r+1) j) u w := by
      intro p hp
      obtain ⟨hp, he⟩ := mem_ends_light.mp hp
      exact mem_ends_light.mpr ⟨sub j hp, he⟩
    refine ⟨R', ?_, ?_⟩
    · intro l hpos hl
      by_cases e : l = r+2
      · subst l; rw [hnew]; exact hrich
      · rw [hsame l (by omega)]; exact hR l hpos (by omega)
    · intro l hpos hl u w
      by_cases e : l = r+2
      · subst l
        by_cases hne : (endsAt (kept G R' (r+2) (r+2)) u w).Nonempty
        · obtain ⟨p, hp⟩ := hne
          obtain ⟨hp, hpu, hpw⟩ := mem_ends_light.mp hp
          have hn := (mem_kept.mp hp).2 0 (r+2) (by omega) hpos le_rfl
          rw [light_slice_whole, hnew] at hn
          have hcount : (endsAt S u w).card ≤ T := by
            by_contra! h
            apply hn
            exact mem_filter.mpr ⟨sub _ hp, by rwa [hpu, hpw]⟩
          exact ((card_le_card (subEnds _ u w)).trans hcount).trans (le_max_right ..)
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
      · exact ((card_le_card (subEnds ..)).trans (hB l hpos (by omega) u w)).trans (le_max_left ..)

/-- There are at most `(j+1)^2` locations and lengths of cuts. After factoring
out `d^j` their extension count costs at most `K^j`. -/
private def lossCost (K j : ℕ) := (j+1)^2 * K^j

private theorem light_loss (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {R : Obstructions W} {k j d K U : ℕ} (hK : 0 < K) (hdeg : ∀ v, G.degree v ≤ K*d)
    (hR : ∀ l, 0 < l → l ≤ k → U * (R l).card ≤ Fintype.card W * d^l) :
    U * (routesWith G j (fun p => ¬ Pass R k p)).card ≤ lossCost K j * (Fintype.card W * d^j) := by
  classical
  let badAt (s : Fin (j+1) × Fin (j+1)) : Finset (Word W j) :=
    if h : 0 < s.2.val ∧ s.2.val ≤ k ∧ s.1.val+s.2.val ≤ j then
      (R s.2.val).biUnion fun q => routesWith G j (fun p => slice p s.1.val s.2.val h.2.2 = q)
    else ∅
  have cover : routesWith G j (fun p => ¬ Pass R k p) ⊆ univ.biUnion badAt := by
    intro p hp
    obtain ⟨hr, hn⟩ := (mem_routesWith ..).mp hp
    by_contra hmiss
    apply hn
    intro b l h hpos hle hm
    apply hmiss
    let s : Fin (j+1) × Fin (j+1) := (⟨b, by omega⟩, ⟨l, by omega⟩)
    refine mem_biUnion.mpr ⟨s, mem_univ _, ?_⟩
    have hs : 0 < s.2.val ∧ s.2.val ≤ k ∧ s.1.val+s.2.val ≤ j := ⟨hpos, hle, h⟩
    simp only [badAt, dif_pos hs]
    exact mem_biUnion.mpr ⟨_, hm, (mem_routesWith ..).mpr ⟨hr, rfl⟩⟩
  have oneCut (s : Fin (j+1) × Fin (j+1)) :
      U * (badAt s).card ≤ K^j * (Fintype.card W * d^j) := by
    by_cases h : 0 < s.2.val ∧ s.2.val ≤ k ∧ s.1.val+s.2.val ≤ j
    · simp only [badAt, dif_pos h]
      have hcount := ((hc W G).2 (K*d) hdeg).1 j s.1.val s.2.val h.2.2
      calc
        _ ≤ U * ((R s.2.val).card * (K*d)^(j-s.2.val)) :=
          Nat.mul_le_mul_left _ (card_biUnion_le_card_mul _ _ _ fun q _ => hcount q)
        _ = (U * (R s.2.val).card) * (K*d)^(j-s.2.val) := (Nat.mul_assoc ..).symm
        _ ≤ (Fintype.card W * d^s.2.val) * (K*d)^(j-s.2.val) :=
          Nat.mul_le_mul_right _ (hR _ h.1 h.2.1)
        _ = K^(j-s.2.val) * (Fintype.card W * (d^s.2.val * d^(j-s.2.val))) := by
          rw [mul_pow]; ac_rfl
        _ = K^(j-s.2.val) * (Fintype.card W * d^j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ ≤ K^j * (Fintype.card W * d^j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (by omega))
    · simp only [badAt, dif_neg h, card_empty, Nat.mul_zero, Nat.zero_le]
  calc
    _ ≤ U * ∑ s, (badAt s).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ s, U * (badAt s).card := mul_sum ..
    _ ≤ ∑ _s : Fin (j+1) × Fin (j+1), K^j * (Fintype.card W * d^j) := sum_le_sum fun s _ => oneCut s
    _ = _ := by simp [lossCost, pow_two, Nat.mul_assoc]

/-- With the indicated denominator for the rich-path estimates the loss is at most
half our minimum-degree lower bound. We use scaled integer counts throughout. -/
private theorem light_many (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {R : Obstructions W} {k j d K : ℕ} (hK : 0 < K) (hd : 2*j ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d)
    (hR : ∀ l, 0 < l → l ≤ k → (lossCost K j * (2*2^j)) * (R l).card ≤ Fintype.card W * d^l) :
    Fintype.card W * d^j ≤ (2*2^j) * (kept G R k j).card := by
  classical
  let A := routesWith G j (fun _ => True)
  let B := routesWith G j (fun p => ¬ Pass R k p)
  have hbad : (2*2^j) * B.card ≤ Fintype.card W * d^j := by
    apply Nat.le_of_mul_le_mul_left (c := lossCost K j)
    · simpa only [Nat.mul_assoc] using light_loss (j := j) hc hK hmax hR
    · unfold lossCost; positivity
  have part (P : Word W j → Prop) [DecidablePred P] : A.filter P = routesWith G j P := by
    ext p; simp [A]
  have hsplit : (kept G R k j).card + B.card = A.card := by
    simpa only [part, kept, B] using card_filter_add_card_filter_not (s := A) (Pass R k)
  have hpow : d^j ≤ 2^j*(d-j)^j := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have htotal : Fintype.card W * d^j ≤ 2^j * A.card := calc
    _ ≤ Fintype.card W * (2^j*(d-j)^j) := Nat.mul_le_mul_left _ hpow
    _ = 2^j * (Fintype.card W * (d-j)^j) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((hc W G).1 d j hmin)
  have hdbl : 2*(Fintype.card W * d^j) ≤ (2*2^j)*(kept G R k j).card + (2*2^j)*B.card := calc
    _ ≤ 2*(2^j*A.card) := Nat.mul_le_mul_left 2 htotal
    _ = _ := by rw [← hsplit, ← Nat.mul_assoc, Nat.mul_add]
  omega

/-- A largest ordered-end fiber, with the factor `n` on the two sides cancelled. -/
private theorem light_outer [Fintype W] {j d C : ℕ} (P : Finset (Word W j))
    (hn : 0 < Fintype.card W) (h : Fintype.card W * d^j ≤ C * P.card) :
    ∃ z z' : W, d^j ≤ C * Fintype.card W * (endsAt P z z').card := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp hn
  let f (v : W × W) := (endsAt P v.1 v.2).card
  obtain ⟨⟨z, z'⟩, _, hmax⟩ := exists_max_image univ f univ_nonempty
  have hcap : P.card ≤ f (z,z') * (Fintype.card W * Fintype.card W) := calc
    _ ≤ f (z,z') * (univ : Finset (W × W)).card := by
      refine card_le_mul_card_image_of_maps_to (f := fun p : Word W j => (firstV p, lastV p))
        (fun _ _ => mem_univ _) _ ?_
      rintro ⟨u,w⟩ huw
      refine (card_le_card ?_).trans (hmax (u,w) huw)
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      exact mem_ends_light.mpr ⟨hp, Prod.mk.inj he⟩
    _ = _ := by simp
  refine ⟨z, z', Nat.le_of_mul_le_mul_left (c := Fintype.card W) ?_ hn⟩
  calc
    _ ≤ C * P.card := h
    _ ≤ C * (f (z,z') * (Fintype.card W * Fintype.card W)) := Nat.mul_le_mul_left _ hcap
    _ = Fintype.card W * (C * Fintype.card W * (endsAt P z z').card) := by dsimp [f]; ac_rfl

open Classical in
private theorem light_inner_pair [Fintype W] {m L : ℕ} {R : Obstructions W}
    (hB : EndBound G R (m+1) L) (z z' u w : W) :
    ((endsAt (kept G R (m+1) (m+3)) z z').filter fun p => firstV (slice p 1 (m+1) (by omega)) = u ∧
      lastV (slice p 1 (m+1) (by omega)) = w).card ≤ L := by
  classical
  let cut (p : Word W (m+3)) := slice p 1 (m+1) (by omega)
  refine (card_le_card_of_injOn (t := endsAt (kept G R (m+1) (m+1)) u w) cut ?_ ?_).trans
    (hB _ (by omega) le_rfl u w)
  · intro p hp
    obtain ⟨hp, hu, hw⟩ := mem_filter.mp hp
    exact mem_ends_light.mpr ⟨kept_slice (mem_ends_light.mp hp).1 _, hu, hw⟩
  · intro p hp q hq he
    obtain ⟨_, hpf, hpt⟩ := mem_ends_light.mp (mem_filter.mp hp).1
    obtain ⟨_, hqf, hqt⟩ := mem_ends_light.mp (mem_filter.mp hq).1
    exact eq_of_cut_ends (by omega : 1+(m+1) ≤ m+3) le_rfl (by omega) he
      (hpf.trans hqf.symm) (hpt.trans hqt.symm)

open Classical in
private theorem light_inner_vertex [Fintype W] {m L : ℕ} {R : Obstructions W}
    (hB : EndBound G R (m+1) L) (z z' v : W) :
    ((endsAt (kept G R (m+1) (m+3)) z z').filter fun p =>
      v ∈ innerSet (slice p 1 (m+1) (by omega))).card ≤ m * L^2 := by
  classical
  let pos (a : Fin m) : Fin ((m+3)+1) := ⟨a.val+2, by omega⟩
  let F (a : Fin m) := hitAt (kept G R (m+1) (m+3)) z v z' (pos a)
  have hhit (a : Fin m) : (F a).card ≤ L^2 :=
    light_hit hB z v z' (pos a) (by dsimp [pos]; omega) (by dsimp [pos]; omega)
      (by dsimp [pos]; omega) (by dsimp [pos]; omega)
  calc
    _ ≤ (univ.biUnion F).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp, i, hi0, hi1, hiv⟩ := mem_filter.mp hp
      let a : Fin m := ⟨i.val-1, by omega⟩
      apply mem_biUnion.mpr
      refine ⟨a, mem_univ _, mem_filter.mpr ⟨hp, ?_⟩⟩
      have he : pos a = ⟨1+i.val, by omega⟩ := Fin.ext (by change i.val-1+2 = 1+i.val; omega)
      exact (congrArg p he).trans hiv
    _ ≤ (univ : Finset (Fin m)).card * L^2 := card_biUnion_le_card_mul _ _ _ fun a _ => hhit a
    _ = _ := by simp

/-- Short rich paths are scarce, so many long paths survive with uniformly bounded
local multiplicities, even after fixing both outer ends. -/
theorem light (hc : PathCountsLaw) (hh : HeavyLaw) : LightLaw := by
  classical
  intro J m K hK
  let j := m+3
  let C := 2*2^j
  let U := lossCost K j * C
  have hU : 0 < U := by dsimp [U, lossCost, C]; positivity
  obtain ⟨L, dstar, hL, levels⟩ := light_levels hh J m K U hK hU m le_rfl
  let L' := C + L + m*L^2
  refine ⟨L', max dstar (2*j), by dsimp only [L']; omega, ?_⟩
  intro W _ G _ d hn hd hfree hmin hmax
  obtain ⟨R, hR, hB⟩ := levels W G d ((le_max_left ..).trans hd) hfree hmax
  have hdj : 2*j ≤ d := (le_max_right ..).trans hd
  have hsize := light_many (j := j) hc hK hdj hmin hmax hR
  obtain ⟨z, z', hlarge⟩ := light_outer (kept G R (m+1) j) hn hsize
  let S := endsAt (kept G R (m+1) j) z z'
  have hS (p) (hp : p ∈ S) : Route G p ∧ firstV p = z ∧ lastV p = z' := by
    obtain ⟨hp, he⟩ := mem_ends_light.mp hp
    exact ⟨(mem_kept.mp hp).1, he⟩
  have hdpos : 0 < d := by dsimp [j] at hdj; omega
  have hne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hdpos j).trans_le hlarge))
  obtain ⟨p, hp⟩ := hne
  refine ⟨z, z', S, ?_, hS, ?_, ?_, ?_⟩
  · obtain ⟨hr, hf, ht⟩ := hS p hp
    intro he
    have hv := congrArg Fin.val (hr.1 (hf.trans (he.trans ht.symm)))
    change 0 = m+3 at hv
    omega
  · have hC : C ≤ L' := by dsimp only [L']; omega
    exact hlarge.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  · intro u w
    exact (light_inner_pair hB z z' u w).trans (by dsimp only [L']; omega)
  · intro v
    exact (light_inner_vertex hB z z' v).trans (by dsimp only [L']; omega)

end Erdos571.Work
