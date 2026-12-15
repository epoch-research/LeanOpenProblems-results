import Submission.Windows

/-!
# There are many walks following a mild policy

Start with all directed edges, enforcing only `turn` while extending the walks.
This is possible because, among the incoming edges to a vertex, very few can
have few permitted continuations. Then impose the rarer forbidden events by
a union bound over the positions where they can occur.
-/

namespace Erdos571
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace WalkCount
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D m L M i j : ℕ}
    {s : Finset (ℕ → V)} {R : Rules V}

/-- It suffices to give a relative upper bound inside a window. -/
lemma localize (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p) (hd : Dist s 0 L)
    (hij : i ≤ j) (hj : j ≤ L)
    (hb : ∀ t ⊆ s, Dist t i j → m * #t ≤ Fintype.card V * D ^ (j-i)) :
    m * #s ≤ Fintype.card V * D ^ L := by
  obtain ⟨t, ht, dt, hc⟩ := shrink hD hs hd le_rfl (Nat.zero_le i) hij hj
  rw [Nat.sub_zero] at hc
  calc
    _ ≤ m * (D ^ (L-(j-i)) * #t) := Nat.mul_le_mul_left _ hc
    _ = D ^ (L-(j-i)) * (m * #t) := by ring
    _ ≤ D ^ (L-(j-i)) * (Fintype.card V * D ^ (j-i)) := Nat.mul_le_mul_left _ (hb t ht dt)
    _ = _ := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (by omega : j-i ≤ L)]

omit [Fintype V] in
/-- In any set of incoming vertices, every pair contributes at least one
allowed turn. -/
lemma turn_sum (R : Rules V) (u : Finset V) :
    #u * #u ≤ 2 * ∑ x ∈ u, #(u.filter (R.turn x)) := by
  have hc (x : V) (_ : x ∈ u) :
      #u ≤ #(u.filter (R.turn x)) + #(u.filter (fun y => R.turn y x)) := by
    rw [← card_filter_add_card_filter_not (s := u) (R.turn x)] -- only the LHS
    exact Nat.add_le_add_left (card_le_card (by
      intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, (R.total x y).resolve_left h⟩)) _
  have h := cap_sum hc
  rwa [sum_add_distrib, ← swap_filter u u R.turn, ← two_mul] at h

omit [Fintype V] in
lemma slow_le (R : Rules V) (u : Finset V) (M D : ℕ) :
    2 * M * #(u.filter (fun x => 4 * M * #(u.filter (R.turn x)) < D)) ≤ D := by
  let b := u.filter (fun x => 4 * M * #(u.filter (R.turn x)) < D)
  change 2 * M * #b ≤ D
  by_cases h : #b = 0
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  calc
    #b * (2 * M * #b) = 2 * M * (#b * #b) := by ring
    _ ≤ 2 * M * (2 * ∑ x ∈ b, #(b.filter (R.turn x))) :=
      Nat.mul_le_mul_left _ (turn_sum R b)
    _ = ∑ x ∈ b, 4 * M * #(b.filter (R.turn x)) := by rw [← mul_sum]; ring
    _ ≤ #b * D := sum_cap (by
      intro x hx
      refine le_trans ?_ (mem_filter.mp hx).2.le
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _))))

def Timely (G : SimpleGraph V) (R : Rules V) (M D : ℕ) (x a : V) : Prop :=
  D ≤ 4 * M * #((ng G a).filter (R.turn x))

lemma late_bound (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G (i+1) p)
    (hd : Dist s 0 (i+1)) (h : ∀ p ∈ s, ¬ Timely G R M D (p i) (p (i+1))) :
    2 * M * #s ≤ Fintype.card V * D ^ (i+1) := by
  refine localize hD hs hd (Nat.le_succ i) le_rfl ?_
  intro t ht dt
  rw [show i.succ - i = 1 by omega, pow_one, ← card_univ]
  apply count_fibers_mul (fun p => p (i+1)) (fun _ _ => mem_univ _)
  intro a _
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun p => p i) ?_ ?_))
    (slow_le R (ng G a) M D)
  · intro p hp
    obtain ⟨hpt,e⟩ := mem_filter.mp hp
    have hh := h p (ht hpt)
    have he := (hs p (ht hpt) i (Nat.lt_succ_self _)).symm
    rw [e] at hh he
    exact mem_filter.mpr ⟨(mem_ng ..).mpr he, lt_of_not_ge hh⟩
  · intro p hp q hq e
    obtain ⟨hpt,ep⟩ := mem_filter.mp hp
    obtain ⟨hqt,eq⟩ := mem_filter.mp hq
    apply dt _ hpt _ hqt
    intro b hb hb'
    rcases eq_or_lt_of_le hb with rfl|h'
    · exact e
    · rw [show b = i+1 by omega, ep, eq]

/-- Turns alone, without requiring simplicity. -/
def Turns (R : Rules V) (l : ℕ) (p : ℕ → V) := ∀ a, a+2 ≤ l → R.turn (p a) (p (a+2))

def appendV (l : ℕ) (p : ℕ → V) (x : V) : ℕ → V := fun i => if i ≤ l then p i else x

lemma more_rows (G : SimpleGraph V) (R : Rules V)
    (hs : ∀ p ∈ s, Steps G (i+1) p) (hd : Dist s 0 (i+1))
    (ht : ∀ p ∈ s, Turns R (i+1) p) (hm : ∀ p ∈ s, Timely G R M D (p i) (p (i+1))) :
    ∃ t : Finset (ℕ → V), (∀ p ∈ t, Steps G (i+2) p) ∧ Dist t 0 (i+2) ∧
      (∀ p ∈ t, Turns R (i+2) p) ∧ #s * D ≤ 4 * M * #t := by
  let out (p : ℕ → V) := (ng G (p (i+1))).filter (R.turn (p i))
  let r := s.sigma out
  let ext (w : Σ _ : ℕ → V, V) := appendV (i+1) w.1 w.2
  have pre (p q : ℕ → V) (hp : p ∈ s) (hq : q ∈ s) (x y : V)
      (h : ∀ a, 0 ≤ a → a ≤ i+2 → ext ⟨p,x⟩ a = ext ⟨q,y⟩ a) :
      (⟨p,x⟩ : Σ _ : ℕ → V, V) = ⟨q,y⟩ := by
    have eq : p = q := hd p hp q hq (by
      intro a ha hb
      simpa [ext, appendV, hb] using h a ha (by omega))
    have eq' : x = y := by simpa [ext, appendV] using h _ (Nat.zero_le _) le_rfl
    rw [eq, eq']
  refine ⟨r.image ext, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hps,hpx⟩ := mem_sigma.mp hp
    intro a ha
    by_cases h : a < i+1
    · simpa [ext, appendV, h.le, show a ≤ i by omega] using hs p hps a h
    · rw [show a = i+1 by omega]
      simpa [ext, appendV] using (mem_ng ..).mp (mem_filter.mp hpx).1
  · intro v hv w hw e
    obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨⟨q,y⟩,hq,rfl⟩ := mem_image.mp hw
    exact congrArg ext (pre _ _ (mem_sigma.mp hp).1 (mem_sigma.mp hq).1 _ _ e)
  · intro q hq
    obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hps,hpx⟩ := mem_sigma.mp hp
    intro a ha
    by_cases h : a+2 ≤ i+1
    · simpa [ext, appendV, h, show a ≤ i+1 by omega] using ht p hps a h
    · rw [show a = i by omega]
      simpa [ext, appendV] using (mem_filter.mp hpx).2
  · have hi : Set.InjOn ext ↑r := by
      rintro ⟨p,x⟩ hp ⟨q,y⟩ hq eq
      exact pre _ _ (mem_sigma.mp hp).1 (mem_sigma.mp hq).1 _ _ (fun a _ _ => congrFun eq a)
    rw [card_image_iff.mpr hi, card_sigma, mul_sum]
    exact cap_sum hm

lemma initial (G : SimpleGraph V) (R : Rules V) :
    ∃ s : Finset (ℕ → V), (∀ p ∈ s, Steps G 1 p) ∧ Dist s 0 1 ∧
      (∀ p ∈ s, Turns R 1 p) ∧ #s = ec G := by
  let ext (w : Σ _ : V, V) := appendV 0 (fun _ => w.1) w.2
  let r := (univ : Finset V).sigma (ng G)
  have pre (w z : Σ _ : V, V) (h : ∀ i, 0 ≤ i → i ≤ 1 → ext w i = ext z i) : w = z := by
    obtain ⟨x,y⟩ := w
    obtain ⟨u,v⟩ := z
    have e : x = u := h 0 le_rfl (by decide)
    have f : y = v := h 1 (by decide) le_rfl
    rw [e,f]
  refine ⟨r.image ext, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨w, hw,rfl⟩ := mem_image.mp hq
    intro a ha
    rw [show a = 0 by omega]
    exact (mem_ng ..).mp (mem_sigma.mp hw).2
  · intro p hp q hq e
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hq
    exact congrArg ext (pre w z e)
  · intro _ _ a ha
    omega
  · have hi : Function.Injective ext := fun _ _ e => pre _ _ (fun a _ _ => congrFun e a)
    rw [card_image_of_injective _ hi, card_sigma]
    rfl

lemma keep_half {b g N C : ℕ} (h : N ≤ C * (g + b)) (hb : 2 * C * b ≤ N) :
    N ≤ 2 * C * g := by
  rw [mul_add] at h
  rw [mul_assoc] at hb ⊢
  omega

lemma many_turns (L M : ℕ) (hL : 1 ≤ L) (hM : 0 < M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ)
      (R : Rules V), (∀ x, #(ng G x) ≤ D) → Fintype.card V * D ≤ M * ec G →
      ∃ s : Finset (ℕ → V), (∀ p ∈ s, Steps G L p) ∧ Dist s 0 L ∧
        (∀ p ∈ s, Turns R L p) ∧ Fintype.card V * D ^ L ≤ C * #s := by
  induction L, hL using Nat.le_induction with
  | base =>
    refine ⟨M,hM,?_⟩
    intro V _ G D R _ hm
    obtain ⟨s,hs,hd,ht,hc⟩ := initial G R
    exact ⟨s,hs,hd,ht,by rwa [pow_one, hc]⟩
  | succ j hj ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨2*C*(4*C),by positivity,?_⟩
    intro V _ G D R hD he
    obtain ⟨s,hs,hd,ht,hc⟩ := H G D R hD he
    obtain _|i := j
    · omega
    let f := fun p : ℕ → V => Timely G R C D (p i) (p (i+1))
    let u := s.filter f
    let v := s.filter (fun p => ¬f p)
    have hu : u ⊆ s := filter_subset _ _
    have hv : v ⊆ s := filter_subset _ _
    have hw : Fintype.card V * D ^ (i+1) ≤ 2*C * #u := by
      refine keep_half (b := #v) ?_ ?_
      · simpa only [u,v,card_filter_add_card_filter_not] using hc
      · exact late_bound (R := R) hD (fun p hp => hs p (hv hp)) (hd.subset hv)
          (fun p hp => (mem_filter.mp hp).2)
    obtain ⟨t,hst,hdt,htt,hct⟩ := more_rows (M := C) (D := D) G R
      (fun p hp => hs p (hu hp)) (hd.subset hu) (fun p hp => ht p (hu hp))
      (fun p hp => (mem_filter.mp hp).2)
    refine ⟨t,hst,hdt,htt,?_⟩
    rw [pow_succ, ← mul_assoc]
    refine (Nat.mul_le_mul_right D hw).trans ?_
    rw [mul_assoc, mul_assoc (2*C)]
    exact Nat.mul_le_mul_left _ hct

lemma pair_bound (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p) (hd : Dist s 0 L)
    (hm : Mild G D m R) (hi : i+2 ≤ L) (h : ∀ p ∈ s, R.bad (p i) (p (i+1)) (p (i+2))) :
    m * #s ≤ Fintype.card V * D ^ L := by
  refine localize hD hs hd (i := i) (by omega) hi ?_
  intro t ht dt
  rw [Nat.add_sub_cancel_left, ← card_univ]
  apply count_fibers_mul (fun p => p (i+1)) (fun _ _ => mem_univ _)
  intro a _
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun p => (p i, p (i+2))) ?_ ?_)) (hm.pair a)
  · intro p hp
    obtain ⟨hpt,e⟩ := mem_filter.mp hp
    have had := hs p (ht hpt)
    apply mem_filter.mpr
    rw [← e]
    exact ⟨mem_product.mpr ⟨(mem_ng ..).mpr (had i (by omega)).symm,
      (mem_ng ..).mpr (had (i+1) (by omega))⟩, h p (ht hpt)⟩
  · intro p hp q hq e
    obtain ⟨hpt,ep⟩ := mem_filter.mp hp
    obtain ⟨hqt,eq⟩ := mem_filter.mp hq
    apply dt _ hpt _ hqt
    intro j hj hj'
    rcases show j = i ∨ j = i+1 ∨ j = i+2 by omega with rfl|rfl|rfl
    · exact (Prod.mk.inj e).1
    · exact ep.trans eq.symm
    · exact (Prod.mk.inj e).2

lemma avoid_bound (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p) (hd : Dist s 0 L)
    (hm : Mild G D m R) (hi : i+2 ≤ j) (hj : j ≤ L)
    (h : ∀ p ∈ s, R.ban (p i) (p (j-1)) (p j)) :
    m * #s ≤ Fintype.card V * D ^ L := by
  refine localize hD hs hd (show i ≤ j by omega) hj ?_
  intro t ht dt
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨u,hu,du,hc⟩ := window t i j (m := m) (b := D) (by
      intro v hv p _ eq
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
        (fun q => q (j+1)) ?_ ((dt.subset hv).right eq))) (hm.avoid (p i) (p j))
      intro q hq
      rw [← eq q hq i le_rfl (by omega), ← eq q hq j (by omega) le_rfl]
      exact mem_filter.mpr ⟨(mem_ng ..).mpr (hs _ (ht (hv hq)) j (by omega)), h _ (ht (hv hq))⟩)
    refine hc.trans ((Nat.mul_le_mul_left _
      (rows_le hD (fun p hp => hs p (ht (hu hp))) du (by omega) (by omega))).trans_eq ?_)
    rw [show j.succ - i = j-i+1 by omega, pow_succ', mul_left_comm]

lemma back_bound (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p) (hd : Dist s 0 L)
    (hm : Mild G D m R) (hi : i+2 ≤ j) (hj : j ≤ L)
    (h : ∀ p ∈ s, R.ban (p j) (p (i+1)) (p i)) :
    m * #s ≤ Fintype.card V * D ^ L := by
  refine localize hD hs hd (show i ≤ j by omega) hj ?_
  intro t ht dt
  obtain ⟨u,hu,du,hc⟩ := window t (i+1) j (m := m) (b := D) (by
    intro v hv p _ eq
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
      (fun q => q i) ?_ ((dt.subset hv).left eq))) (hm.avoid (p j) (p (i+1)))
    intro q hq
    rw [← eq q hq j (by omega) le_rfl, ← eq q hq (i+1) le_rfl (by omega)]
    exact mem_filter.mpr ⟨(mem_ng ..).mpr (hs _ (ht (hv hq)) i (by omega)).symm, h _ (ht (hv hq))⟩)
  refine hc.trans ((Nat.mul_le_mul_left _
    (rows_le hD (fun p hp => hs p (ht (hu hp))) du (by omega) hj)).trans_eq ?_)
  rw [show j - i = j-(i+1)+1 by omega, pow_succ', mul_left_comm]

/-- A uniform violation can only occur at one of a bounded number of windows. -/
lemma discard (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p) (hd : Dist s 0 L)
    (hm : Mild G D m R) (ht : ∀ p ∈ s, Turns R L p) (hb : ∀ p ∈ s, ¬Follows G R L p) :
    m * #s ≤ (L+1) * (3 * (L+1)) * (Fintype.card V * D ^ L) := by
  let f (z : ℕ × ℕ) := s.filter fun p => z.1+2 ≤ z.2 ∧ z.2 ≤ L ∧
    ((z.1+2 = z.2 ∧ R.bad (p z.1) (p (z.1+1)) (p (z.1+2))) ∨
      R.ban (p z.1) (p (z.2-1)) (p z.2) ∨ R.ban (p z.2) (p (z.1+1)) (p z.1))
  have cov (p) (hp : p ∈ s) : ∃ z ∈ range (L+1) ×ˢ range (L+1), p ∈ f z := by
    by_contra hn
    have ok (i j : ℕ) (hij : i+2 ≤ j) (hj : j ≤ L) :
        ¬ ((i+2 = j ∧ R.bad (p i) (p (i+1)) (p (i+2))) ∨
          R.ban (p i) (p (j-1)) (p j) ∨ R.ban (p j) (p (i+1)) (p i)) := fun h =>
      hn ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
        mem_filter.mpr ⟨hp,hij,hj,h⟩⟩
    have ne (i j : ℕ) (hi : i < j) (hj : j ≤ L) : p i ≠ p j := by
      by_cases e : j = i+1
      · rw [e]
        exact (hs p hp i (by omega)).ne
      intro he
      exact ok i j (by omega) hj (.inr (.inl (by rw [he]; apply R.diag)))
    apply hb p hp
    refine ⟨⟨hs p hp,?_⟩,ht p hp, ?_, ?_, ?_⟩
    · intro i j hi hj e
      exact le_antisymm (le_of_not_gt (fun h => ne j i h hi e.symm))
        (le_of_not_gt (fun h => ne i j h hj e))
    · exact fun i h e => ok i _ le_rfl h (.inl ⟨rfl,e⟩)
    · exact fun i j h h' e => ok i j h h' (.inr (.inl e))
    · exact fun i j h h' e => ok i j h h' (.inr (.inr e))
  have bound (z : ℕ × ℕ) (_ : z ∈ range (L+1) ×ˢ range (L+1)) :
      m * #(f z) ≤ 3 * (Fintype.card V * D ^ L) := by
    obtain ⟨i,j⟩ := z
    rcases (f (i,j)).eq_empty_or_nonempty with h|⟨q,hq⟩
    · simp [h]
    obtain ⟨_,hi,hj,_⟩ := mem_filter.mp hq
    change i+2 ≤ j at hi
    change j ≤ L at hj
    let b (p : ℕ → V) := R.bad (p i) (p (i+1)) (p (i+2))
    let a (p : ℕ → V) := R.ban (p i) (p (j-1)) (p j)
    let c (p : ℕ → V) := R.ban (p j) (p (i+1)) (p i)
    have hsub : f (i,j) ⊆ s.filter b ∪ s.filter a ∪ s.filter c := by
      intro p hp
      obtain ⟨hp,_,_,h|h|h⟩ := mem_filter.mp hp
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hp,h.2⟩))))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hp,h⟩))))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,h⟩))
    have cv := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    refine (Nat.mul_le_mul_left m cv).trans ?_
    rw [mul_add, mul_add]
    have h1 := pair_bound (s := s.filter b) hD (fun p hp => hs p (mem_filter.mp hp).1)
      (hd.subset (filter_subset _ _)) hm (hi.trans hj) (fun _ hp => (mem_filter.mp hp).2)
    have h2 := avoid_bound (s := s.filter a) hD (fun p hp => hs p (mem_filter.mp hp).1)
      (hd.subset (filter_subset _ _)) hm hi hj (fun _ hp => (mem_filter.mp hp).2)
    have h3 := back_bound (s := s.filter c) hD (fun p hp => hs p (mem_filter.mp hp).1)
      (hd.subset (filter_subset _ _)) hm hi hj (fun _ hp => (mem_filter.mp hp).2)
    omega
  refine (count_cover_mul f cov bound).trans_eq ?_
  rw [card_product, card_range]
  ring

end WalkCount

open WalkCount

/-- A mild policy still allows a positive fraction of the expected number of
walks of any given length in a graph of bounded maximum-to-average degree. -/
theorem many_walks (L M : ℕ) (hL : 1 ≤ L) (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ)
      (R : Rules V), (∀ x, #(ng G x) ≤ D) → Fintype.card V * D ≤ M * ec G →
      Mild G D m R →
      ∃ s : Finset (ℕ → V), (∀ p ∈ s, Follows G R L p) ∧ Dist s 0 L ∧
        Fintype.card V * D ^ L ≤ m * #s := by
  obtain ⟨C,hC,H⟩ := many_turns L M hL hM
  let a := (L+1) * (3 * (L+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a * (2*C), by positivity, ?_⟩
  intro V _ G D R hD he hm
  obtain ⟨s,hs,hd,ht,hc⟩ := H G D R hD he
  let g := s.filter (Follows G R L)
  let b := s.filter (fun p => ¬Follows G R L p)
  have hb : b ⊆ s := filter_subset _ _
  have bd : 2*C * #b ≤ Fintype.card V * D ^ L := by
    refine Nat.le_of_mul_le_mul_left ?_ ha
    rw [← mul_assoc]
    exact discard hD (s := b) (fun p hp => hs p (hb hp)) (hd.subset hb) hm
      (fun p hp => ht p (hb hp)) (fun p hp => (mem_filter.mp hp).2)
  refine ⟨g,fun _ hp => (mem_filter.mp hp).2,hd.subset (filter_subset _ _),?_⟩
  refine (keep_half (g := #g) ?_ bd).trans (Nat.mul_le_mul_right _ ?_)
  · rwa [show #g + #b = #s from card_filter_add_card_filter_not _]
  · simpa using Nat.mul_le_mul_right (2*C) (show 1 ≤ a from ha)

end
end Erdos571
