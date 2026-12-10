import Submission.Interfaces

/-!
# Clusters from heavy routes

We count rooted routes by their prefixes, and heavy routes through a fixed
second vertex by their first vertex and their suffix. Double counting gives
many suffixes supported by the same distinct first vertices. Proper-segment
sparsity controls both endpoint multiplicities and the cost of greedily
packing internally disjoint routes.
-/

namespace E571

open Route Finset

variable {W : Type} {j : ℕ}

private theorem mem_between_iff [Fintype W] {P : Finset (Route W j)} {u v : W}
    {r : Route W j} : r ∈ between P u v ↔ r ∈ P ∧ r.start = u ∧ r.finish = v := by
  simp [between]

private theorem mem_heavy_iff [Fintype W] {P : Finset (Route W j)} {T : ℕ}
    {r : Route W j} : r ∈ heavy P T ↔ r ∈ P ∧ T < (between P r.start r.finish).card := by
  simp [heavy]

private theorem seg_at (r : Route W j) (a n : ℕ) (h : a + n ≤ j) (i : Fin (n + 1))
    (b : Fin (j + 1)) (e : a + i.val = b.val) : r.seg a n h i = r b :=
  congrArg r (Fin.ext e)

/-- Delete the first vertex. This is a segment so its multiplicity is covered by `SparseProper`. -/
private def suffix {n : ℕ} (r : Route W (n + 1)) : Route W n := r.seg 1 n (by omega)

private theorem suffix_at {n : ℕ} (r : Route W (n + 1)) (i : Fin (n + 1)) :
    suffix r i = r i.succ := by
  apply seg_at
  simp [Nat.add_comm]

private theorem suffix_finish {n : ℕ} (r : Route W (n + 1)) : (suffix r).finish = r.finish :=
  suffix_at r (Fin.last n)

private theorem head_suffix_ext {n : ℕ} {r t : Route W (n + 1)} (h : r.start = t.start)
    (e : suffix r = suffix t) : r = t := by
  funext i
  refine Fin.cases h (fun b => ?_) i
  simpa only [suffix_at] using congrFun e b

private def initial {n : ℕ} (r : Route W (n + 1)) : Route W n := fun i => r i.castSucc

private theorem initial_finish_ext {n : ℕ} {r t : Route W (n + 1)} (h : initial r = initial t)
    (e : r.finish = t.finish) : r = t := by
  funext i
  exact Fin.lastCases e (fun b => congrFun h b) i

private theorem initial_walk {n : ℕ} {G : SimpleGraph W} {r : Route W (n + 1)} (h : Walk G r) :
    Walk G (initial r) := fun i => h i.castSucc

private theorem last_step {n : ℕ} {G : SimpleGraph W} {r : Route W (n + 1)} (h : Walk G r) :
    G.Adj (initial r).finish r.finish := h (Fin.last n)

/-- At most `D^n` different length-`n` walks starting at a specified vertex. -/
private theorem rooted_count [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (u : W) (n : ℕ) (P : Finset (Route W n))
    (hP : ∀ r ∈ P, Walk G r ∧ r.start = u) : P.card ≤ D ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, card_le_one]
    intro r hr t ht
    funext i
    have ei : i = 0 := Fin.ext (show i.val = 0 by omega)
    subst i
    exact (hP r hr).2.trans (hP t ht).2.symm
  | succ n ih =>
    have hp : (P.image initial).card ≤ D ^ n := by
      apply ih
      intro p h
      obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      exact ⟨initial_walk (hP r hr).1, (hP r hr).2⟩
    calc
      P.card ≤ D * (P.image initial).card := by
        apply card_le_mul_card_image
        intro p _
        refine le_trans (card_le_card_of_injOn (t := G.neighborFinset p.finish) finish ?_ ?_)
          (hdeg p.finish)
        · intro r hr
          obtain ⟨hr, e⟩ := mem_filter.mp hr
          exact (G.mem_neighborFinset _ _).mpr (e ▸ last_step (hP r hr).1)
        · intro r hr t ht e
          exact initial_finish_ext ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm) e
      _ ≤ D * D ^ n := Nat.mul_le_mul_left _ hp
      _ = D ^ (n + 1) := (pow_succ' ..).symm

/-- Splitting at any given position, retaining the meeting vertex in both pieces, loses no data. -/
private theorem split_injective {m : ℕ} (hm : m ≤ j) : Function.Injective
    (fun r : Route W j => (r.seg 0 m (by omega), r.seg m (j - m) (by omega))) := by
  intro r t e
  funext i
  by_cases hi : i.val ≤ m
  · let b : Fin (m + 1) := ⟨i.val, by omega⟩
    have h := congrFun (congrArg Prod.fst e) b
    exact (seg_at r 0 m (by omega) b i (by simp [b])).symm.trans
      (h.trans (seg_at t 0 m (by omega) b i (by simp [b])))
  · let b : Fin (j - m + 1) := ⟨i.val - m, by omega⟩
    have h := congrFun (congrArg Prod.snd e) b
    have hb : m + b.val = i.val := by dsimp [b]; omega
    exact (seg_at r m (j - m) (by omega) b i hb).symm.trans (h.trans (seg_at t m (j - m) (by omega) b i hb))

open scoped Classical in
/-- Fixing the vertex at a specified internal position leaves at most `L²` choices. -/
private theorem hits_at_count [Fintype W] {P : Finset (Route W j)} {L : ℕ} (hP : SparseProper P L)
    (u v x : W) (i : Fin (j + 1)) (hi : 0 < i.val) (hj : i.val < j) :
    ((between P u v).filter (fun r => r i = x)).card ≤ L * L := by
  let left (r : Route W j) := r.seg 0 i.val (by omega)
  let right (r : Route W j) := r.seg i.val (j - i.val) (by omega)
  let X := between (P.image left) u x
  let Y := between (P.image right) x v
  have hX : X.card ≤ L := hP 0 i.val (by omega) hi hj u x
  have hY : Y.card ≤ L := hP i.val (j - i.val) (by omega) (by omega) (by omega) x v
  calc
    _ ≤ (X ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun r => (left r, right r))
      · intro r hr
        obtain ⟨hr, hix⟩ := mem_filter.mp hr
        obtain ⟨hr, hu, hv⟩ := mem_between_iff.mp hr
        apply mem_product.mpr
        constructor
        · exact mem_between_iff.mpr ⟨mem_image_of_mem left hr,
            (seg_at r 0 i.val (by omega) 0 0 (by simp)).trans hu,
            (seg_at r 0 i.val (by omega) (Fin.last _) i (by simp)).trans hix⟩
        · exact mem_between_iff.mpr ⟨mem_image_of_mem right hr,
            (seg_at r i.val (j - i.val) (by omega) 0 i (by simp)).trans hix,
            (seg_at r i.val (j - i.val) (by omega) (Fin.last _) (Fin.last _) (by simp; omega)).trans hv⟩
      · exact (split_injective hj.le).injOn
    _ = X.card * Y.card := card_product ..
    _ ≤ L * L := Nat.mul_le_mul hX hY

private theorem suffix_avoids_start {n : ℕ} {G : SimpleGraph W} {r : Route W (n + 1)} (h : Path G r)
    (i : Fin (n + 1)) : suffix r i ≠ r.start := by
  rw [suffix_at]
  exact h.2.ne (Fin.succ_ne_zero i)

private theorem first_step {n : ℕ} {G : SimpleGraph W} {r : Route W (n + 1)} (h : Walk G r) :
    G.Adj (suffix r).start r.start := by
  rw [start, suffix_at]
  exact (h 0).symm

/-- A version of averaging that never rounds or divides. -/
private theorem scaled_average {α : Type} (X : Finset α) (f : α → ℕ) {b K : ℕ}
    (h : X.card * b < K * ∑ x ∈ X, f x) : ∃ x ∈ X, b < K * f x := by
  by_contra! hn
  have he : (∑ x ∈ X, K * f x) ≤ ∑ _ ∈ X, b := sum_le_sum hn
  rw [← mul_sum] at he
  exact h.not_ge (by simpa only [sum_const, Nat.nsmul_eq_mul] using he)

open scoped Classical in
/-- Count every route once by its suffix; within a suffix fiber the first vertex suffices. -/
private theorem support_count {n : ℕ} (P : Finset (Route W (n + 1))) (X : Finset W)
    (hx : ∀ r ∈ P, r.start ∈ X) :
    P.card ≤ ∑ y ∈ P.image suffix,
      (X.filter (fun a => ∃ r ∈ P, r.start = a ∧ suffix r = y)).card := by
  calc
    _ = ∑ y ∈ P.image suffix, (P.filter (fun r => suffix r = y)).card := card_eq_sum_card_image ..
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      apply card_le_card_of_injOn start
      · intro r hr
        obtain ⟨hr, he⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨hx r hr, r, hr, rfl, he⟩
      · intro r hr t ht e
        exact head_suffix_ext e ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm)

/-- Retain suffixes of degree greater than `D/(2Q)`. There are more than `N/(2Q)` of them. -/
private theorem trim_count {β : Type} (Y : Finset β) (c : β → ℕ) {D N Q : ℕ}
    (hY : Y.card ≤ N) (hc : ∀ y ∈ Y, c y ≤ D) (h : D * N < Q * ∑ y ∈ Y, c y) :
    N < (2 * Q) * (Y.filter (fun y => D < (2 * Q) * c y)).card := by
  let good := Y.filter (fun y => D < (2 * Q) * c y)
  have he : (2 * Q) * (∑ y ∈ Y, c y) ≤ Y.card * D + good.card * ((2 * Q) * D) := calc
    _ = ∑ y ∈ Y, (2 * Q) * c y := mul_sum ..
    _ ≤ ∑ y ∈ Y, (D + if D < (2 * Q) * c y then (2 * Q) * D else 0) := by
      apply sum_le_sum
      intro y hy
      split_ifs with hh
      · exact (Nat.mul_le_mul_left (2 * Q) (hc y hy)).trans (Nat.le_add_left _ _)
      · omega
    _ = _ := by simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, good]
  change N < (2 * Q) * good.card
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  have hy := Nat.mul_le_mul_right D hY
  nlinarith only [h, he, hy]

open scoped Classical in
/-- One greedy step. After deleting the chosen vertices, every surviving suffix still has
more than `D/(4Q)` supporters. Average in the other direction to choose a new supporter. -/
private theorem support_step {α β : Type} (X U : Finset α) (Z : Finset β) (R : α → β → Prop)
    [DecidableRel R] {D Q : ℕ} (hX : X.card ≤ D) (hU : 4 * Q * U.card ≤ D) (hZ : Z.Nonempty)
    (hz : ∀ y ∈ Z, D < 2 * Q * (X.filter (R · y)).card) :
    ∃ a ∈ X \ U, Z.card < (4 * Q) * (Z.filter (R a)).card := by
  let V := X \ U
  have hd (y : β) (hy : y ∈ Z) : D < (4 * Q) * (V.filter (R · y)).card := by
    have he : X.filter (R · y) \ U = V.filter (R · y) := by
      ext a
      simp only [V, mem_filter, mem_sdiff]
      tauto
    have hcut := card_le_card_sdiff_add_card (s := X.filter (R · y)) (t := U)
    rw [he] at hcut
    have hh := Nat.mul_le_mul_left (4 * Q) hcut
    nlinarith only [hh, hz y hy, hU]
  have hV : V.card ≤ D := (card_le_card (sdiff_subset (s := X) (t := U))).trans hX
  apply scaled_average V (fun a => (Z.filter (R a)).card)
  calc
    _ ≤ D * Z.card := Nat.mul_le_mul_right _ hV
    _ = ∑ _ ∈ Z, D := by simp [mul_comm]
    _ < ∑ y ∈ Z, (4 * Q) * (V.filter (R · y)).card := sum_lt_sum_of_nonempty hZ hd
    _ = (4 * Q) * ∑ y ∈ Z, (V.filter (R · y)).card := (mul_sum ..).symm
    _ = _ := congrArg ((4 * Q) * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := V) (t := Z) R).symm

/-- A dense incidence relation contains `s` distinct left vertices with a large common fiber. -/
private theorem common_support {α β : Type} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidableRel R] {D N Q s : ℕ} (hX : X.card ≤ D) (hY : Y.card ≤ N) (hD : 4 * Q * s ≤ D)
    (h : D * N < Q * ∑ y ∈ Y, (X.filter (R · y)).card) :
    ∃ U ⊆ X, ∃ Z ⊆ Y, U.card = s ∧ N < (2 * Q * (4 * Q) ^ s) * Z.card ∧
      ∀ a ∈ U, ∀ y ∈ Z, R a y := by
  classical
  let good := Y.filter (fun y => D < (2 * Q) * (X.filter (R · y)).card)
  have hg : N < (2 * Q) * good.card := trim_count Y _ hY
    (fun y _ => (card_filter_le ..).trans hX) h
  have hchoose : ∀ n ≤ s, ∃ U ⊆ X, ∃ Z ⊆ good, U.card = n ∧ N < (2 * Q * (4 * Q) ^ n) * Z.card ∧
      ∀ a ∈ U, ∀ y ∈ Z, R a y := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, empty_subset _, good, Subset.rfl, card_empty, by simpa using hg, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨U, hUX, Z, hZg, hU, hbig, hsupp⟩ := ih (by omega)
      have hZ : Z.Nonempty := by
        apply card_pos.mp
        by_contra! hnz
        have : Z.card = 0 := by omega
        simp [this] at hbig
      have hcut : 4 * Q * U.card ≤ D := by
        rw [hU]
        exact (Nat.mul_le_mul_left _ (show n ≤ s by omega)).trans hD
      obtain ⟨a, ha, hac⟩ := support_step X U Z R hX hcut hZ
        (fun y hy => (mem_filter.mp (hZg hy)).2)
      obtain ⟨haX, haU⟩ := mem_sdiff.mp ha
      refine ⟨insert a U, insert_subset haX hUX, Z.filter (R a), (filter_subset ..).trans hZg,
        by rw [card_insert_of_notMem haU, hU], ?_, ?_⟩
      · calc
          N < _ := hbig
          _ ≤ (2 * Q * (4 * Q) ^ n) * ((4 * Q) * (Z.filter (R a)).card) := Nat.mul_le_mul_left _ hac.le
          _ = _ := by rw [pow_succ]; ring
      · intro b hb y hy
        rcases mem_insert.mp hb with rfl | hb
        · exact (mem_filter.mp hy).2
        · exact hsupp b hb y (mem_filter.mp hy).1
  obtain ⟨U, hU, Z, hZ, hrest⟩ := hchoose s le_rfl
  exact ⟨U, hU, Z, hZ.trans (filter_subset ..), hrest⟩

open scoped Classical in
/-- Among the prefixes there is one with more than `D/C` different final vertices.
The penultimate vertex is outside the chosen set because its whole suffix avoids that set. -/
private theorem terminal_neighbors [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {D C k : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (u : W) (U : Finset W)
    (Z : Finset (Route W (k + 1))) (hz : ∀ z ∈ Z, Walk G z ∧ z.start = u)
    (havoid : ∀ z ∈ Z, ∀ i, z i ∉ U) (hcount : D ^ (k + 1) < C * Z.card) :
    ∃ v ∉ U, D < C * ((Z.image finish).filter (G.Adj v)).card := by
  let P := Z.image initial
  have hP : P.card ≤ D ^ k := by
    apply rooted_count hdeg u
    intro p hp
    obtain ⟨z, hzZ, rfl⟩ := mem_image.mp hp
    exact ⟨initial_walk (hz z hzZ).1, (hz z hzZ).2⟩
  have hav : P.card * D < C * ∑ p ∈ P, (Z.filter (fun z => initial z = p)).card := by
    rw [← card_eq_sum_card_image initial Z]
    exact (Nat.mul_le_mul_right D hP).trans_lt ((pow_succ D k) ▸ hcount)
  obtain ⟨p, hp, hc⟩ := scaled_average P _ hav
  have he : (Z.filter (fun z => initial z = p)).card ≤
      ((Z.image finish).filter (G.Adj p.finish)).card := by
    apply card_le_card_of_injOn finish
    · intro z h
      obtain ⟨hzZ, e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem finish hzZ, e ▸ last_step (hz z hzZ).1⟩
    · intro z h t h' e
      exact initial_finish_ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) e
  refine ⟨p.finish, ?_, hc.trans_le (Nat.mul_le_mul_left _ he)⟩
  obtain ⟨z, hzZ, rfl⟩ := mem_image.mp hp
  exact havoid z hzZ (Fin.last k).castSucc

private def internalPos (i : Fin (j - 1)) : Fin (j + 1) := ⟨i.val + 1, by omega⟩

private theorem internalPos_covers (i : Fin (j + 1)) (h₀ : 0 < i.val) (h₁ : i.val < j) :
    ∃ t : Fin (j - 1), internalPos t = i := by
  refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
  change i.val - 1 + 1 = i.val
  omega

private def apart (r t : Route W j) : Prop :=
  ∀ i b : Fin (j + 1), 0 < i.val → i.val < j → 0 < b.val → b.val < j → r i ≠ t b

private theorem apart_symm {r t : Route W j} (h : apart r t) : apart t r :=
  fun i b hi hi' hb hb' => (h b i hb hb' hi hi').symm

private def blockSize (j L : ℕ) := (j - 1) * ((j - 1) * (L * L)) + 1

/-- Greedily pack internally disjoint routes. Each vertex blocks at most `(j−1)L²`
routes, so the cost of selecting a route (including removing itself) is at most `blockSize`. -/
private theorem jump_of_many [Fintype W] {G : SimpleGraph W} {P : Finset (Route W j)} {M L : ℕ}
    (hpaths : P ⊆ paths G j) (hP : SparseProper P L) (u v : W)
    (h : M * blockSize j L < (between P u v).card) : Jump G j M u v := by
  classical
  let F := between P u v
  let I : Finset (Fin (j - 1)) := univ
  let hits (x : W) := I.biUnion (fun b => F.filter (fun r => r (internalPos b) = x))
  have hhit (x : W) : (hits x).card ≤ (j - 1) * (L * L) := by
    have hb (b : Fin (j - 1)) : (F.filter (fun r => r (internalPos b) = x)).card ≤ L * L := by
      apply hits_at_count hP
      · change 0 < b.val + 1; omega
      · change b.val + 1 < j; omega
    exact (I.card_biUnion_le_card_mul _ _ (fun b _ => hb b)).trans_eq (by simp [I])
  let ban (r : Route W j) := insert r (I.biUnion (fun i => hits (r (internalPos i))))
  have hban (r : Route W j) : (ban r).card ≤ blockSize j L := by
    have hb := I.card_biUnion_le_card_mul (fun i => hits (r (internalPos i))) _ (fun i _ => hhit _)
    calc
      _ ≤ (I.biUnion (fun i => hits (r (internalPos i)))).card + 1 := card_insert_le ..
      _ ≤ I.card * ((j - 1) * (L * L)) + 1 := Nat.add_le_add_right hb _
      _ = _ := by simp [blockSize, I]
  have hsafe (r t : Route W j) (ht : t ∈ F) (hout : t ∉ ban r) : apart r t := by
    intro i b hi hi' hb hb' e
    obtain ⟨i, rfl⟩ := internalPos_covers i hi hi'
    obtain ⟨b, rfl⟩ := internalPos_covers b hb hb'
    apply hout
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr
      ⟨b, mem_univ _, mem_filter.mpr ⟨ht, e.symm⟩⟩⟩)
  have hpack : ∀ n ≤ M, ∃ J ⊆ F, J.card = n ∧ ∀ r ∈ J, ∀ t ∈ J, r ≠ t → apart r t := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨J, hJF, hJ, hpair⟩ := ih (by omega)
      have hroom : (J.biUnion ban).card < F.card := calc
        _ ≤ J.card * blockSize j L := J.card_biUnion_le_card_mul ban _ (fun r _ => hban r)
        _ ≤ M * blockSize j L := Nat.mul_le_mul_right _ (by omega)
        _ < _ := h
      obtain ⟨t, ht, htout⟩ := exists_mem_notMem_of_card_lt_card hroom
      have hf (r) (hr : r ∈ J) : t ∉ ban r := fun e => htout (mem_biUnion.mpr ⟨r, hr, e⟩)
      have htJ : t ∉ J := fun e => hf t e (mem_insert_self ..)
      refine ⟨insert t J, insert_subset ht hJF, by rw [card_insert_of_notMem htJ, hJ], ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
      · exact (hab rfl).elim
      · exact apart_symm (hsafe b _ ht (hf b hbJ))
      · exact hsafe a _ ht (hf a haJ)
      · exact hpair a haJ b hbJ hab
  obtain ⟨J, hJF, hJ, hpair⟩ := hpack M le_rfl
  refine ⟨J, ?_, hJ.ge, hpair⟩
  intro r hr
  obtain ⟨hrP, he⟩ := mem_between_iff.mp (hJF hr)
  exact mem_between_iff.mpr ⟨hpaths hrP, he⟩

/-- Too many heavy routes force a cluster. The endpoint-density constant `B` is
independent of the desired number `M` of internally disjoint paths. Writing
`C = (2 * Q) * (4 * Q)^s`, the proof takes `B = C * L` and `D₀ = 4 * Q * s + C * s`. -/
theorem heavy_cluster (j L Q s : ℕ) (hj : 2 ≤ j) :
    ∃ B : ℕ, ∀ M : ℕ, ∃ T D₀ : ℕ,
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → (∀ v, G.degree v ≤ D) →
        ∀ A : Finset (Route W j), A ⊆ paths G j → SparseProper A L →
          Fintype.card W * D ^ j < (heavy A T).card * Q → Cluster G j s M B D := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  let C := 2 * Q * (4 * Q) ^ s
  refine ⟨C * L, fun M => ⟨M * blockSize (k + 2) L, 4 * Q * s + C * s, ?_⟩⟩
  intro W inst G dec D hD hdeg A hpaths hproper hdense
  let H := heavy A (M * blockSize (k + 2) L)
  let second (r : Route W (k + 2)) := (suffix r).start
  have hav : (univ : Finset W).card * D ^ (k + 2) <
      Q * ∑ w : W, (H.filter (fun r => second r = w)).card := by
    rw [← card_eq_sum_card_fiberwise (s := H) (f := second) (t := univ) (fun _ _ => mem_univ _),
      card_univ, Nat.mul_comm Q]
    exact hdense
  obtain ⟨u, -, hu⟩ := scaled_average univ _ hav
  let F := H.filter (fun r => second r = u)
  change D ^ (k + 2) < Q * F.card at hu
  let X := G.neighborFinset u
  let Y := F.image suffix
  let R (a : W) (z : Route W (k + 1)) := ∃ r ∈ F, r.start = a ∧ suffix r = z
  have hF {r : Route W (k + 2)} (hr : r ∈ F) : r ∈ H ∧ (suffix r).start = u := mem_filter.mp hr
  have hFA {r} (hr : r ∈ F) : r ∈ A := (mem_heavy_iff.mp (hF hr).1).1
  have hpath {r} (hr : r ∈ F) : Path G r := mem_paths.mp (hpaths (hFA hr))
  have hx : ∀ r ∈ F, r.start ∈ X := by
    intro r hr
    exact (G.mem_neighborFinset ..).mpr ((hF hr).2 ▸ first_step (hpath hr).1)
  have hy : ∀ z ∈ Y, Walk G z ∧ z.start = u := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact ⟨(path_seg (hpath hr) 1 (k + 1) (by omega)).1, (hF hr).2⟩
  have hrel : D * D ^ (k + 1) < Q * ∑ z ∈ Y, (X.filter (R · z)).card := by
    rw [← pow_succ']
    exact hu.trans_le (Nat.mul_le_mul_left _ (support_count F X hx))
  obtain ⟨U, hUX, Z, hZY, hU, hZ, hsupp⟩ := common_support X Y R (hdeg u)
    (rooted_count hdeg u _ Y hy) (show 4 * Q * s ≤ D by omega) hrel
  change D ^ (k + 1) < C * Z.card at hZ
  have havoid : ∀ z ∈ Z, ∀ i, z i ∉ U := by
    intro z hz i ha
    obtain ⟨r, hr, ea, ez⟩ := hsupp (z i) ha z hz
    exact suffix_avoids_start (hpath hr) i ((congrFun ez i).trans ea.symm)
  let S := Z.image finish
  have hmult : Z.card ≤ L * S.card := by
    apply card_le_mul_card_image
    intro b _
    refine (card_le_card ?_).trans (hproper 1 (k + 1) (by omega) (by omega) (by omega) u b)
    intro z hz
    obtain ⟨hzZ, hb⟩ := mem_filter.mp hz
    obtain ⟨r, hr, ez⟩ := mem_image.mp (hZY hzZ)
    exact mem_between_iff.mpr ⟨mem_image.mpr ⟨r, hFA hr, ez⟩, (hy z (hZY hzZ)).2, hb⟩
  obtain ⟨v, hvU, hv⟩ := terminal_neighbors hdeg u U Z (fun z hz => hy z (hZY hz)) havoid hZ
  have hsD : C * s ≤ D := by omega
  refine ⟨U, S, u, v, ?_, ?_, hvU, hU.ge, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro b ha hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    exact havoid z hz (Fin.last _) ha
  · exact fun h => G.notMem_neighborFinset_self u (hUX h)
  · exact fun a ha => (G.mem_neighborFinset u a).mp (hUX ha)
  · rw [filter_congr_decidable S (G.Adj v) (fun _ => Classical.propDecidable _)]
    exact (Nat.lt_of_mul_lt_mul_left (hsD.trans_lt hv)).le
  · change D ^ (k + 1) ≤ (C * L) * S.card
    exact (hZ.le.trans (Nat.mul_le_mul_left C hmult)).trans_eq (Nat.mul_assoc ..).symm
  · intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    obtain ⟨r, hr, ea, ez⟩ := hsupp a ha z hz
    apply jump_of_many hpaths hproper
    have ef : r.finish = z.finish := (suffix_finish r).symm.trans (congrArg finish ez)
    simpa only [ea, ef] using (mem_heavy_iff.mp (hF hr).1).2

end E571
