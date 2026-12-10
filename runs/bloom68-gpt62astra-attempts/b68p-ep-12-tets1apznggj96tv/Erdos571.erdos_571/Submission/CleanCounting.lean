import Submission.Interfaces

/-! Bounds on the number of simple indexed paths, and on extensions of a fixed segment. -/
namespace E571.CleanCounting

open Route Finset

variable {W : Type} {n : ℕ}

theorem seg_self (r : Route W n) : r.seg 0 n (by omega) = r := by
  funext i
  exact congrArg r (Fin.ext (Nat.zero_add _))

theorem seg_seg (r : Route W n) {a i b j : ℕ} (hi : a+i ≤ n) (hj : b+j ≤ i) :
    (r.seg a i hi).seg b j hj = r.seg (a+b) j (by omega) := by
  funext t
  exact congrArg r (Fin.ext (Nat.add_assoc _ _ _).symm)

private def init (r : Route W (n+1)) : Route W n := fun i => r i.castSucc
private def tail (r : Route W (n+1)) : Route W n := fun i => r i.succ

private theorem init_walk {G : SimpleGraph W} {r : Route W (n+1)} (hr : Walk G r) :
    Walk G (init r) := fun i => hr i.castSucc

private theorem tail_walk {G : SimpleGraph W} {r : Route W (n+1)} (hr : Walk G r) :
    Walk G (tail r) := fun i => hr i.succ

variable [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {D : ℕ}

open scoped Classical in
private theorem card_le_init (hd : ∀ v, G.degree v ≤ D) (P : Finset (Route W (n+1)))
    (hP : ∀ r ∈ P, Walk G r) : P.card ≤ D * (P.image init).card := by
  apply card_le_mul_card_image
  intro p _
  refine (card_le_card_of_injOn (t := G.neighborFinset p.finish) finish ?_ ?_).trans (hd _)
  · intro r hr
    obtain ⟨hrP, e⟩ := mem_filter.mp hr
    have hstep : G.Adj (init r).finish r.finish := hP r hrP (Fin.last n)
    exact (G.mem_neighborFinset _ _).mpr (e ▸ hstep)
  · intro r hr s hs h
    have e := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
    funext i
    exact Fin.lastCases h (fun b => congrFun e b) i

open scoped Classical in
private theorem card_le_tail (hd : ∀ v, G.degree v ≤ D) (P : Finset (Route W (n+1)))
    (hP : ∀ r ∈ P, Walk G r) : P.card ≤ D * (P.image tail).card := by
  apply card_le_mul_card_image
  intro p _
  refine (card_le_card_of_injOn (t := G.neighborFinset p.start) start ?_ ?_).trans (hd _)
  · intro r hr
    obtain ⟨hrP, e⟩ := mem_filter.mp hr
    have hstep : G.Adj (tail r).start r.start := (hP r hrP 0).symm
    exact (G.mem_neighborFinset _ _).mpr (e ▸ hstep)
  · intro r hr s hs h
    have e := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
    funext i
    exact Fin.cases h (fun b => congrFun e b) i

/-- The walks containing a member of `B` at a fixed position have at most
`D` choices per edge outside that segment. -/
theorem extensions_le (hd : ∀ v, G.degree v ≤ D) {j : ℕ} (B : Finset (Route W j))
    {n a : ℕ} (h : a+j ≤ n) (P : Finset (Route W n))
    (hP : ∀ r ∈ P, Walk G r ∧ r.seg a j h ∈ B) : P.card ≤ B.card * D^(n-j) := by
  classical
  have full {b : ℕ} (hb : b+j ≤ j) (S : Finset (Route W j))
      (hs : ∀ r ∈ S, r.seg b j hb ∈ B) : S.card ≤ B.card := by
    obtain rfl : b = 0 := by omega
    apply card_le_card
    intro r hr
    simpa only [seg_self] using hs r hr
  induction n generalizing a with
  | zero =>
    obtain rfl : j = 0 := by omega
    simpa using full h P (fun r hr => (hP r hr).2)
  | succ n ih =>
    by_cases he : j = n+1
    · subst j
      simpa using full h P (fun r hr => (hP r hr).2)
    have hj : j ≤ n := by omega
    have hp : D * (B.card * D^(n-j)) = B.card * D^(n+1-j) := by
      rw [show n+1-j = n-j+1 by omega, pow_succ]; ring
    rw [← hp]
    by_cases h' : a+j ≤ n
    · apply (card_le_init hd P (fun r hr => (hP r hr).1)).trans (Nat.mul_le_mul_left D ?_)
      apply ih h'
      intro p hm
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
      exact ⟨init_walk (hP r hr).1, (hP r hr).2⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
      have hb : b+j ≤ n := by omega
      apply (card_le_tail hd P (fun r hr => (hP r hr).1)).trans (Nat.mul_le_mul_left D ?_)
      apply ih hb
      intro p hm
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
      have e : (tail r).seg b j hb = r.seg (b+1) j h := by
        funext i
        apply congrArg r
        apply Fin.ext
        dsimp [seg, tail]; omega
      exact ⟨tail_walk (hP r hr).1, e ▸ (hP r hr).2⟩

/-- One greedy extension step. At most `n+1` neighbors are disallowed by simplicity. -/
private theorem greedy_step {K : ℕ} (hD : 2*K*(n+1) ≤ D) (hd : ∀ v, D ≤ K * G.degree v) :
    (paths G n).card * D ≤ (2*K) * (paths G (n+1)).card := by
  classical
  let choices (r : Route W n) := G.neighborFinset r.finish \ univ.image r
  have hchoice (r : Route W n) : D ≤ 2*K * (choices r).card := by
    have hs : (univ.image r).card ≤ n+1 := by
      simpa using (card_image_le (s := univ) (f := r))
    have hdeg : G.degree r.finish ≤ (choices r).card + (n+1) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hs _)
    have h := Nat.mul_le_mul_left (2*K) hdeg
    rw [Nat.mul_add] at h
    have hh : D+D ≤ 2*K * G.degree r.finish := by
      simpa only [two_mul, Nat.add_mul] using Nat.add_le_add (hd r.finish) (hd r.finish)
    omega
  have hsnoc : ((paths G n).sigma choices).card ≤ (paths G (n+1)).card := by
    apply card_le_card_of_injOn (fun x => Fin.snoc x.1 x.2)
    · rintro ⟨r,v⟩ h
      obtain ⟨hr, hv⟩ := mem_sigma.mp h
      have hp := mem_paths.mp hr
      obtain ⟨hnext, hfresh⟩ := mem_sdiff.mp hv
      apply mem_paths.mpr
      refine ⟨?_, Fin.snoc_injective_iff.mpr ⟨hp.2, ?_⟩⟩
      · intro i
        refine Fin.lastCases ?_ (fun b => ?_) i
        · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
            (G.mem_neighborFinset _ _).mp hnext
        · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.1 b
      · rintro ⟨i,hi⟩
        exact hfresh (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    · rintro ⟨r,v⟩ _ ⟨s,w⟩ _ h
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.mp h
      rfl
  calc
    _ = ∑ _r ∈ paths G n, D := by simp
    _ ≤ ∑ r ∈ paths G n, 2*K * (choices r).card := sum_le_sum (fun r _ => hchoice r)
    _ = (2*K) * ((paths G n).sigma choices).card := by rw [card_sigma, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hsnoc

/-- Division-free form of the greedy lower bound `N (D/(2K))^n`. -/
theorem paths_lower {K n : ℕ} (hD : 2*K*n ≤ D) (hd : ∀ v, D ≤ K * G.degree v) :
    Fintype.card W * D^n ≤ (2*K)^n * (paths G n).card := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, one_mul, ← card_univ]
    apply card_le_card_of_injOn (fun x _i => x)
    · intro x _
      exact mem_paths.mpr ⟨fun i => i.elim0, fun i j _ => Fin.ext (by omega)⟩
    · intro x _ y _ h
      exact congrFun h 0
  | succ n ih =>
    have hprev := ih ((Nat.mul_le_mul_left (2*K) (Nat.le_succ n)).trans hD)
    have hstep := greedy_step hD hd
    calc
      _ = (Fintype.card W * D^n) * D := by rw [pow_succ, mul_assoc]
      _ ≤ ((2*K)^n * (paths G n).card) * D := Nat.mul_le_mul_right _ hprev
      _ = (2*K)^n * ((paths G n).card * D) := mul_assoc ..
      _ ≤ (2*K)^n * ((2*K) * (paths G (n+1)).card) := Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [pow_succ]; ac_rfl

end E571.CleanCounting
