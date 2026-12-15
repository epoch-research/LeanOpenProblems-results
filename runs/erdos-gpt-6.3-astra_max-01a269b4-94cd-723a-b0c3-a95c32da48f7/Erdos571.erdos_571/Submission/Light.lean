import Submission.Policy
import Submission.Windows

/-!
# Bounded multiplicity on short windows

If there are many admissible walks with the same two endpoints, they cannot
all hit a small set (induction on shorter windows). Thus we get a rich pair.
Many different penultimate vertices then permit increasing the length of the
rich connection by two, all the way to `k` or `k-1`. Either case is precluded
by the policy.
-/

namespace Erdos571
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type}

lemma Dist.split {s : Finset (ℕ → V)} {i a j l r : ℕ} (hd : Dist s i j)
    (left : ∀ t ⊆ s, Dist t i a → #t ≤ l) (right : ∀ t ⊆ s, Dist t a j → #t ≤ r) :
    #s ≤ l * r := by
  obtain ⟨t,ht,dt,hc⟩ := window s a j (m := 1) (b := l) (by
    intro u hu p _ e
    rw [one_mul]
    apply left u hu
    intro q hq w hw he
    apply hd _ (hu hq) _ (hu hw)
    intro b hb hj
    rcases le_total b a with h|h
    · exact he b hb h
    · exact (e q hq b h hj).trans (e w hw b h hj).symm)
  rw [one_mul] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (right _ ht dt))

namespace Safe

variable [Fintype V] {G : SimpleGraph V} {Z k D q C B L i j : ℕ} {x y : V}
    {p : ℕ → V} {s : Finset (ℕ → V)}

abbrev Works (G : SimpleGraph V) (Z k D q B L : ℕ) (p : ℕ → V) :=
  Follows G (rules G Z k D q B) L p

lemma fwd_active (hw : Works G Z k D q B L p) (hi : i+2 ≤ j) (hj : j ≤ L)
    {t : ℕ} (ht : t ≤ k) (hr : Rich G Z t (p i) (p j)) :
    Active G Z D q t (p (j-1)) (p i) := by
  by_contra h
  exact hw.fwd i j hi hj (.inr ⟨t,ht,hr,h⟩)

lemma back_active (hw : Works G Z k D q B L p) (hi : i+2 ≤ j) (hj : j ≤ L)
    {t : ℕ} (ht : t ≤ k) (hr : Rich G Z t (p i) (p j)) :
    Active G Z D q t (p (i+1)) (p j) := by
  by_contra h
  exact hw.back i j hi hj (.inr ⟨t,ht,hr.symm,h⟩)

lemma not_primary (hw : Works G Z k D q B L p) (hi : i+2 ≤ j) (hj : j ≤ L) :
    ¬ S G Z k D q (p i) (p j) := by
  intro h
  exact hw.fwd i j hi hj (.inl (.inr ⟨hw.ne (by omega) (by omega),h⟩))

lemma primary (x y : V) (a : Active G Z D q k x y) : S G Z k D q x y := by
  exact le_trans a (Nat.mul_le_mul_right _ (by omega : q ≤ 4*q))

lemma no_k (hw : Works G Z k D q B L p) (hi : i+3 ≤ j) (hj : j ≤ L) :
    ¬ Rich G Z k (p i) (p j) := fun hr =>
  not_primary (i := i+1) hw hi hj (primary _ _ (back_active hw (by omega) hj le_rfl hr))

lemma raise_once (cap : Caps G Z k D q C) (hw : Works G Z k D q B L p)
    (hi : i+2 ≤ j) (hj : j ≤ L) {t : ℕ} (ht : t ≤ k) (hr : Rich G Z t (p i) (p j)) :
    Rich G Z (t+1) (p i) (p (j-1)) :=
  ((fwd_active hw hi hj ht hr).extend (hw.ne (by omega) (by omega)).symm cap.big).symm

omit [Fintype V] in
lemma promote {t : ℕ} (ht : t ≤ k) (hr : Rich G Z t x y)
    (step : ∀ a, a+2 ≤ k → Rich G Z a x y → Rich G Z (a+2) x y) :
    Rich G Z k x y ∨ Rich G Z (k-1) x y := by
  by_cases h : t+2 ≤ k
  · exact promote h (step _ h hr) step
  rcases (show t = k ∨ t = k-1 by omega) with rfl|e
  · exact .inl hr
  · rw [e] at hr; exact .inr hr
termination_by k-t

/-- If the endpoints are rich at either terminal length and the walk has
length two, they are both active and thus the codegree cannot be large. -/
lemma codegree_bound (hw : Works G Z k D q B L p) (hi : i+2 ≤ L)
    (h : Rich G Z k (p i) (p (i+2)) ∨ Rich G Z (k-1) (p i) (p (i+2))) :
    #(ng G (p i) ∩ ng G (p (i+2))) ≤ B := by
  by_contra! hlarge
  apply hw.good _ hi
  rcases h with h|h
  · have f := fwd_active hw (i := i) le_rfl hi le_rfl h
    rw [show i+2-1=i+1 by omega] at f
    exact ⟨Or.inl (primary _ _ f),
      Or.inl (primary _ _ (back_active hw le_rfl hi le_rfl h)),hlarge⟩
  · have f := fwd_active hw (i := i) le_rfl hi (Nat.sub_le _ _) h
    rw [show i+2-1=i+1 by omega] at f
    exact ⟨Or.inr f,Or.inr (back_active hw le_rfl hi (Nat.sub_le _ _) h),hlarge⟩

/-- At most constantly many different penultimate vertices are possible
when the endpoints are rich at *any* length up to `k`. -/
theorem penultimate_le (hk : 0 < k) (cap : Caps G Z k D q C) (hs : ∀ p ∈ s, Works G Z k D q B L p)
    (hi : i+2 ≤ j) (hj : j ≤ L) (hx : ∀ p ∈ s, p i = x) (hy : ∀ p ∈ s, p j = y)
    {t : ℕ} (ht : t ≤ k) (hr : Rich G Z t x y) :
    #(s.image (fun p => p (j-1))) ≤ B+C+Z+2 := by
  let u := s.image fun p => p (j-1)
  by_contra! hlarge
  change B+C+Z+2 < #u at hlarge
  have he (b : V) (hb : b ∈ u) : G.Adj y b := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have e := ((hs _ hp).edge (j-1) (by omega)).symm
    rwa [show j-1+1=j by omega,hy p hp] at e
  have step (a : ℕ) (ha : a+2 ≤ k) (r : Rich G Z a x y) : Rich G Z (a+2) x y := by
    apply Rich.snoc r.1 (show Z+2 < #u by omega)
    intro b hb
    refine ⟨he b hb,?_⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    rw [← hx p hp, ← hy p hp] at r
    rw [← hx p hp]
    exact raise_once cap (hs p hp) hi hj (by omega) r
  have reach := promote ht hr step
  have hr0 : s.Nonempty := by
    by_contra! h; simp [h,u] at hlarge
  obtain ⟨p,hp⟩ := hr0
  rw [← hx p hp, ← hy p hp] at reach
  by_cases h2 : j = i+2
  · subst j
    have hcode := codegree_bound (hs p hp) hj reach
    rw [hx p hp, hy p hp] at hcode
    have sub : u ⊆ ng G x ∩ ng G y := by
      intro b hb
      refine mem_inter.mpr ⟨?_,(mem_ng ..).mpr (he b hb)⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      rw [show i+2-1=i+1 by omega,← hx w hw]
      exact (mem_ng ..).mpr ((hs _ hw).edge i (by omega))
    have := (card_le_card sub).trans hcode
    omega
  rcases reach with r|r
  · exact no_k (hs _ hp) (by omega) hj r
  have h3 : j = i+3 := by
    by_contra hn
    have r' := raise_once cap (hs _ hp) hi hj (Nat.sub_le _ _) r
    rw [Nat.sub_add_cancel hk] at r'
    exact (no_k (i := i) (j := j-1) (hs _ hp) (by omega) (by omega)) r'
  have nS : ¬S G Z k D q x y := by
    rw [← hx p hp, ← hy p hp]
    exact not_primary (hs _ hp) hi hj
  rw [hx p hp, hy p hp] at r
  have sub : u ⊆ (ng G y).filter (T G Z k D q x) := by
    intro b hb
    refine mem_filter.mpr ⟨(mem_ng ..).mpr (he b hb),?_⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have f : T G Z k D q (w (j-1)) x := by
      rw [← hx w hw, ← hy w hw] at r
      rw [← hx w hw]
      exact fwd_active (hs w hw) hi hj (Nat.sub_le _ _) r
    rw [← hx w hw, show j-1=i+2 by omega] at f ⊢
    exact (hs _ hw).turn i (by omega) f
  have := (card_le_card sub).trans (cap.down x y nS)
  omega

/-- A uniform bound on multiplicity of windows of length at most `n`. -/
def Bounded (s : Finset (ℕ → V)) (L n N : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ i j, i ≤ j → j ≤ L → j-i ≤ n → Dist t i j →
    ∀ x y, (∀ p ∈ t, p i = x) → (∀ p ∈ t, p j = y) → #t ≤ N

omit [Fintype V] in
lemma short_window (hd : Dist s i j) (hi : j ≤ i+1) (hx : ∀ p ∈ s, p i = x)
    (hy : ∀ p ∈ s, p j = y) : #s ≤ 1 := by
  refine card_le_one.mpr ?_
  intro p hp q hq
  refine hd _ hp _ hq ?_
  intro a ha ha'
  rcases (show a = i ∨ a = j by omega) with rfl|rfl
  · exact (hx p hp).trans (hx q hq).symm
  · exact (hy p hp).trans (hy q hq).symm

omit [Fintype V] in
/-- If we have a bound `N` for shorter windows, specifying even one
internal vertex in addition to the endpoints leaves at most `N^2` choices.
In particular, sufficiently large multiplicity gives richness. -/
lemma rich_of_many {N : ℕ} (hs : ∀ p ∈ s, Line G L p) (hd : Dist s i j)
    (hi : i < j) (hj : j ≤ L) (hk : j-i ≤ k)
    (hx : ∀ p ∈ s, p i = x) (hy : ∀ p ∈ s, p j = y)
    (bound : Bounded s L (j-i-1) N) (hn : k*Z*(N*N) < #s) :
    Rich G Z (j-i) x y := by
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  constructor
  · rw [← hx p hp,← hy p hp]; exact (hs _ hp).ne hi hj
  intro f hf
  let u (z : ℕ × V) := s.filter fun w => 0 < z.1 ∧ z.1 < j-i ∧ w (i+z.1) = z.2
  have small (z : ℕ × V) (_ : z ∈ range (j-i) ×ˢ f) : #(u z) ≤ N*N := by
    rcases (u z).eq_empty_or_nonempty with e|⟨w,hw⟩
    · simp [e]
    obtain ⟨_,h0,h1,_⟩ := mem_filter.mp hw
    have hu : u z ⊆ s := filter_subset _ _
    have val (v) (hv : v ∈ u z) : v (i+z.1) = z.2 := (mem_filter.mp hv).2.2.2
    apply (hd.subset hu).split (a := i+z.1)
    · intro t ht hdt
      exact bound _ (ht.trans hu) _ _ (by omega) (by omega) (by omega) hdt x z.2
        (fun _ h => hx _ (hu (ht h))) (fun _ h => val _ (ht h))
    · intro t ht hdt
      exact bound _ (ht.trans hu) _ _ (by omega) hj (by omega) hdt z.2 y
        (fun _ h => val _ (ht h)) (fun _ h => hy _ (hu (ht h)))
  have hlt : #((range (j-i) ×ˢ f).biUnion u) < #s := by
    refine (card_biUnion_le_card_mul _ _ _ small).trans_lt (lt_of_le_of_lt ?_ hn)
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk (by omega))
  obtain ⟨w,hw,hnw⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun a => w (i+a),⟨?_,?_⟩,hx _ hw,?_,?_⟩
  · intro a ha
    exact (hs _ hw).edge (i+a) (by omega)
  · intro a b ha hb he
    have := (hs _ hw).inj (i+a) (i+b) (by omega) (by omega) he
    omega
  · dsimp only
    rw [Nat.add_sub_of_le hi.le]
    exact hy _ hw
  · intro a ha h'a h
    exact hnw (mem_biUnion.mpr ⟨(a,w (i+a)),mem_product.mpr ⟨mem_range.mpr h'a,h⟩,
      mem_filter.mpr ⟨hw,ha,h'a,rfl⟩⟩)

/-- The constant below does not depend on the number of vertices or degrees. -/
def mult (Z k C B : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let N := mult Z k C B n
    1 + k*Z*(N*N) + N*(B+C+Z+2)

omit [Fintype V] in
lemma mult_pos (n : ℕ) : 0 < mult Z k C B n := by
  cases n <;> rw [mult] <;> omega

lemma bounded (hk : 0 < k) (cap : Caps G Z k D q C)
    (hs : ∀ p ∈ s, Works G Z k D q B L p) (n : ℕ) (hn : n ≤ k) :
    Bounded s L n (mult Z k C B n) := by
  induction n with
  | zero =>
    intro t ht i j hi hj hn hd x y hx hy
    exact short_window hd (by omega) hx hy
  | succ n ih =>
    specialize ih (by omega)
    let N := mult Z k C B n
    intro t ht i j hi hj hlen hd x y hx hy
    by_cases hshort : j ≤ i+1
    · exact (short_window hd hshort hx hy).trans (mult_pos _)
    change #t ≤ 1+k*Z*(N*N)+N*(B+C+Z+2)
    by_cases hsmall : #t ≤ k*Z*(N*N)
    · omega
    have hr := rich_of_many (Z := Z) (k := k) (N := N) (fun p hp => (hs _ (ht hp)).toLine)
      hd (by omega) hj (by omega) hx hy
      (fun u hu a b hai hbj hl => ih u (hu.trans ht) a b hai hbj (by omega))
      (lt_of_not_ge hsmall)
    let f (p : ℕ → V) := p (j-1)
    have hpen : #(t.image f) ≤ B+C+Z+2 := penultimate_le hk cap
      (fun p hp => hs p (ht hp)) (by omega) hj hx hy (by omega) hr
    have hb (v : V) (_ : v ∈ t.image f) : #(t.filter (fun p => f p = v)) ≤ N := by
      refine ih _ ((filter_subset _ _).trans ht) i (j-1) (by omega) (by omega) (by omega) ?_ x v
        (fun _ h => hx _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
      intro p hp q hq e
      apply hd p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      intro a ha haj
      rcases eq_or_lt_of_le haj with rfl|h
      · exact (hy _ (mem_filter.mp hp).1).trans (hy _ (mem_filter.mp hq).1).symm
      · exact e a ha (by omega)
    exact ((card_le_mul_card_image _ _ hb).trans (Nat.mul_le_mul_left _ hpen)).trans
      (Nat.le_add_left ..)

end Safe
end
end Erdos571
