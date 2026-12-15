import Submission.CapThreeSidon_20261128

/-!
# Finite additive ancestry: the ordered-cap-three local rigidity

No conjectural specification is imported.  These lemmas are the local
finite-fiber and growth core of the separate written ancestry argument.
All representation counts are ordered.
-/

open Finset Set AdditiveCombinatorics
open Erdos28CapThreeSidon

namespace Erdos28Ancestry

/-- Under ordered cap three, two edges in a positive difference fiber can
only be consecutive edges in one three-term progression.  The difference
`d` itself need not lie in `A`. -/
theorem partners_consecutive (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (d x y : ℕ) (hd : 0 < d) (hxy : x < y)
    (hx : x ∈ A) (hxd : x+d ∈ A) (hy : y ∈ A) (hyd : y+d ∈ A) :
    y = x+d := by
  rcases lt_trichotomy (x+d) y with h | h | h
  · have hh := offdiag_unique A hcap (x+d) y x (y+d) hxd hy hx hyd h
      (by omega) (by omega)
    omega
  · exact h.symm
  · have hh := offdiag_unique A hcap y (x+d) x (y+d) hy hxd hx hyd h
      (by omega) (by omega)
    omega

/-- Two off-diagonal pairs with a common sum are unique when the ordered
representation bound is known just at that sum. -/
theorem offdiag_unique_at (A : Set ℕ) (a b c d : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) (hs : a+b=c+d)
    (hcap : sumRep A (a+b) ≤ 3) : a=c ∧ b=d := by
  classical
  by_cases h : a=c
  · constructor <;> omega
  · have hne1 : a ≠ b := by omega
    have hne2 : c ≠ d := by omega
    have hne3 : a ≠ c := h
    have hne4 : a ≠ d := by omega
    have hne5 : b ≠ c := by omega
    have hne6 : b ≠ d := by omega
    let T : Finset (ℕ × ℕ) := {(a,b),(b,a),(c,d),(d,c)}
    have hT : T ⊆ Erdos28DifferenceDescent.reps A (a+b) := by
      intro p hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (Erdos28DifferenceDescent.mem_reps A (a+b) a b).mpr ⟨rfl,ha,hb⟩
      · exact (Erdos28DifferenceDescent.mem_reps A (a+b) b a).mpr ⟨by omega,hb,ha⟩
      · exact (Erdos28DifferenceDescent.mem_reps A (a+b) c d).mpr ⟨by omega,hc,hd⟩
      · exact (Erdos28DifferenceDescent.mem_reps A (a+b) d c).mpr ⟨by omega,hd,hc⟩
    have hcard : T.card = 4 := by
      simp [T, Prod.ext_iff, hne1, hne2, hne3, hne4, hne5, hne6,
        Ne.symm hne1, Ne.symm hne2]
    have hle := Finset.card_le_card hT
    rw [hcard, Erdos28DifferenceDescent.reps_card] at hle
    omega

/-- The consecutive-partner conclusion only needs the bound at the
specific crossed sum `x+y+d`, not at every target. -/
theorem partners_consecutive_at (A : Set ℕ)
    (d x y : ℕ) (hd : 0 < d) (hxy : x < y)
    (hx : x ∈ A) (hxd : x+d ∈ A) (hy : y ∈ A) (hyd : y+d ∈ A)
    (hcap : sumRep A (x+y+d) ≤ 3) : y = x+d := by
  rcases lt_trichotomy (x+d) y with h | h | h
  · have hcap' : sumRep A ((x+d)+y) ≤ 3 := by
      have he : (x+d)+y=x+y+d := by omega
      simpa [he] using hcap
    have hh := offdiag_unique_at A (x+d) y x (y+d) hxd hy hx hyd h
      (by omega) (by omega) hcap'
    omega
  · exact h.symm
  · have hcap' : sumRep A (y+(x+d)) ≤ 3 := by
      have he : y+(x+d)=x+y+d := by omega
      simpa [he] using hcap
    have hh := offdiag_unique_at A y (x+d) x (y+d) hy hxd hx hyd h
      (by omega) (by omega) hcap'
    omega

/-- Above an eventual cap-three threshold, a positive larger parent has
at most one successor.  Its smaller summands may be below the threshold. -/
theorem unique_larger_successor_eventually (A : Set ℕ) (T : ℕ)
    (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (b c d : ℕ) (hb : 0 < b) (hbT : T ≤ b)
    (hc : c ∈ A) (hd : d ∈ A) (hcpos : 0 < c) (hdpos : 0 < d)
    (hc_le : c ≤ b) (hd_le : d ≤ b)
    (hbc : b+c ∈ A) (hbd : b+d ∈ A) : c = d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := partners_consecutive_at A b c d hb hlt hc
      (by simpa [Nat.add_comm] using hbc) hd (by simpa [Nat.add_comm] using hbd)
      (hcap (c+d+b) (by omega))
    omega
  · have hh := partners_consecutive_at A b d c hb hgt hd
      (by simpa [Nat.add_comm] using hbd) hc (by simpa [Nat.add_comm] using hbc)
      (hcap (d+c+b) (by omega))
    omega

/-- Three distinct edges with the same positive difference cannot occur. -/
theorem no_three_partners (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (d x y z : ℕ) (hd : 0 < d) (hxy : x < y) (hyz : y < z)
    (hx : x ∈ A) (hxd : x+d ∈ A) (hy : y ∈ A) (hyd : y+d ∈ A)
    (hz : z ∈ A) (hzd : z+d ∈ A) : False := by
  have h1 := partners_consecutive A hcap d x y hd hxy hx hxd hy hyd
  have h2 := partners_consecutive A hcap d x z hd (by omega) hx hxd hz hzd
  omega

/-- Every finite fiber of a positive difference has at most two elements. -/
theorem partner_fiber_card_le_two (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (d : ℕ) (hd : 0 < d) (V : Finset ℕ)
    (hV : ∀ x ∈ V, x ∈ A ∧ x+d ∈ A) : V.card ≤ 2 := by
  classical
  by_cases hVne : V.Nonempty
  · let x := V.min' hVne
    have hx : x ∈ V := Finset.min'_mem V hVne
    have hsub : V ⊆ {x, x+d} := by
      intro y hy
      have hxy : x ≤ y := Finset.min'_le V y hy
      by_cases he : x=y
      · simp [he]
      · have hlt : x<y := by omega
        have hxA := hV x hx
        have hyA := hV y hy
        have h := partners_consecutive A hcap d x y hd hlt hxA.1 hxA.2 hyA.1 hyA.2
        simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have h : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
    simp [h]

/-- Under an eventual cap, a difference has at most two partner edges
whose lower endpoint is above the threshold. -/
theorem large_partner_fiber_eventually (A : Set ℕ) (T : ℕ)
    (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (d : ℕ) (hd : 0 < d) (V : Finset ℕ)
    (hV : ∀ x ∈ V, T ≤ x ∧ x ∈ A ∧ x+d ∈ A) : V.card ≤ 2 := by
  classical
  by_cases hVne : V.Nonempty
  · let x := V.min' hVne
    have hx : x ∈ V := Finset.min'_mem V hVne
    have hsub : V ⊆ {x, x+d} := by
      intro y hy
      have hxy : x ≤ y := Finset.min'_le V y hy
      by_cases he : x=y
      · simp [he]
      · have hlt : x<y := by omega
        have hxA := hV x hx
        have hyA := hV y hy
        have h := partners_consecutive_at A d x y hd hlt hxA.2.1 hxA.2.2
          hyA.2.1 hyA.2.2 (hcap (x+y+d) (by omega))
        simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have h : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
    simp [h]

/-- There is at most one forward sum in which a positive vertex is the
larger summand. -/
theorem unique_larger_successor (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (b c d : ℕ) (hb : 0 < b) (hc : c ∈ A) (hd : d ∈ A)
    (hcpos : 0 < c) (hdpos : 0 < d) (hc_le : c ≤ b) (hd_le : d ≤ b)
    (hbc : b+c ∈ A) (hbd : b+d ∈ A) : c = d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := partners_consecutive A hcap b c d hb hlt hc
      (by simpa [Nat.add_comm] using hbc) hd (by simpa [Nat.add_comm] using hbd)
    omega
  · have hh := partners_consecutive A hcap b d c hb hgt hd
      (by simpa [Nat.add_comm] using hbd) hc (by simpa [Nat.add_comm] using hbc)
    omega

/-- A vertex is terminal for the larger-parent successor relation. -/
def Terminal (A : Set ℕ) (c : ℕ) : Prop :=
  ¬ ∃ d, d ∈ A ∧ d ≤ c ∧ c+d ∈ A

/-- The geometric-growth conclusion survives an eventual cap as soon as
`b` is above the threshold.  No lower bound on the smaller parent is needed. -/
theorem nonterminal_step_grows_eventually (A : Set ℕ) (T : ℕ)
    (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (b c : ℕ) (hbT : T ≤ b) (hcpos : 0 < c) (hcb : c < b)
    (hb : b ∈ A) (hbc : b+c ∈ A) (hnterm : ¬ Terminal A c) :
    (∃ d, d ∈ A ∧ d ≤ c ∧ b=c+d) ∧ 3*b ≤ 2*(b+c) := by
  classical
  have hsome : ∃ d, d ∈ A ∧ d ≤ c ∧ c+d ∈ A := by
    by_contra h
    exact hnterm h
  obtain ⟨d, hd, hdc, hcd⟩ := hsome
  have he := partners_consecutive_at A c d b hcpos (by omega) hd
    (by simpa [Nat.add_comm] using hcd) hb (by simpa [Nat.add_comm] using hbc)
    (hcap (d+b+c) (by omega))
  have he' : b = c+d := by omega
  refine ⟨⟨d,hd,hdc,he'⟩, ?_⟩
  omega

/-- If the smaller parent is not terminal, every larger-parent edge grows
by a factor at least `3/2`.  The identity `b=c+d` is stronger. -/
theorem nonterminal_step_grows (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (b c : ℕ) (hcpos : 0 < c) (hcb : c < b)
    (hb : b ∈ A) (hbc : b+c ∈ A) (hnterm : ¬ Terminal A c) :
    (∃ d, d ∈ A ∧ d ≤ c ∧ b=c+d) ∧ 3*b ≤ 2*(b+c) := by
  classical
  have hsome : ∃ d, d ∈ A ∧ d ≤ c ∧ c+d ∈ A := by
    by_contra h
    exact hnterm h
  obtain ⟨d, hd, hdc, hcd⟩ := hsome
  have he := partners_consecutive A hcap c d b hcpos (by omega) hd
    (by simpa [Nat.add_comm] using hcd) hb (by simpa [Nat.add_comm] using hbc)
  have he' : b = c+d := by omega
  refine ⟨⟨d,hd,hdc,he'⟩, ?_⟩
  omega

/-- The unique larger-parent successor, or the vertex itself at a terminal. -/
noncomputable def successor (A : Set ℕ) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ c, c ∈ A ∧ c ≤ b ∧ b+c ∈ A then b + Nat.find h else b

lemma successor_terminal (A : Set ℕ) (b : ℕ) (h : Terminal A b) : successor A b = b := by
  classical
  unfold Terminal at h
  unfold successor
  simp only [dif_neg h]

/-- A displayed larger-parent edge is exactly the chosen successor. -/
lemma successor_eq_add (A : Set ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hcap : ∀ n, sumRep A n ≤ 3) (b c : ℕ)
    (hb : b ∈ A) (hc : c ∈ A) (hcb : c ≤ b) (hs : b+c ∈ A) :
    successor A b = b+c := by
  classical
  have hex : ∃ d, d ∈ A ∧ d ≤ b ∧ b+d ∈ A := ⟨c,hc,hcb,hs⟩
  have hf := Nat.find_spec hex
  have he := unique_larger_successor A hcap b (Nat.find hex) c (hpos b hb)
    hf.1 hc (hpos _ hf.1) (hpos c hc) hf.2.1 hcb hf.2.2 hs
  simp [successor, hex, he]

/-- A displayed larger-parent edge is the chosen successor even when the
cap holds only eventually, provided the larger parent is above its threshold. -/
lemma successor_eq_add_eventually (A : Set ℕ) (T : ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (b c : ℕ) (hb : b ∈ A) (hbT : T ≤ b) (hc : c ∈ A)
    (hcb : c ≤ b) (hs : b+c ∈ A) : successor A b = b+c := by
  classical
  have hex : ∃ d, d ∈ A ∧ d ≤ b ∧ b+d ∈ A := ⟨c,hc,hcb,hs⟩
  have hf := Nat.find_spec hex
  have he := unique_larger_successor_eventually A T hcap b (Nat.find hex) c
    (hpos b hb) hbT hf.1 hc (hpos _ hf.1) (hpos c hc) hf.2.1 hcb hf.2.2 hs
  simp [successor, hex, he]

/-- Enlarging a finite seed set by `[T,2T]` ensures that every remaining
vertex above `T` has a larger parent above `T`. -/
theorem seed_enlargement (A : Set ℕ) (T : ℕ) (F : Finset ℕ)
    (hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a) :
    ∀ a ∈ A, T ≤ a → a ∈ F ∪ Finset.Icc T (2*T) ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a := by
  intro a ha hTa
  by_cases hf : a ∈ F
  · exact Or.inl (Finset.mem_union_left _ hf)
  by_cases hl : a ≤ 2*T
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hTa,hl⟩))
  rcases hseed a ha with hf' | ⟨b,hb,c,hc,hs⟩
  · exact False.elim (hf hf')
  · by_cases hcb : c ≤ b
    · exact Or.inr ⟨b,hb,c,hc,by omega,hcb,hs⟩
    · exact Or.inr ⟨c,hc,b,hb,by omega,by omega,by omega⟩

/-- An eventual-cap version of the seed-orbit theorem.  The hypothesis
requires the displayed parent above threshold; for a usual finite-seed
hypothesis one obtains it by adding the finite interval `[T,2T]` to the seeds. -/
theorem reachable_from_large_seed (A : Set ℕ) (T : ℕ) (F : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a) :
    ∀ a ∈ A, T ≤ a → ∃ f ∈ F, ∃ k, (successor A)^[k] f = a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hTa
    rcases hseed a ha hTa with hf | ⟨b,hb,c,hc,hTb,hcb,hs⟩
    · exact ⟨a,hf,0,by simp⟩
    · have hb_lt : b < a := by have := hpos c hc; omega
      obtain ⟨f,hf,k,hk⟩ := ih b hb_lt hb hTb
      refine ⟨f,hf,k+1,?_⟩
      rw [Function.iterate_succ_apply', hk,
        successor_eq_add_eventually A T hpos hcap b c hb hTb hc hcb
          (by simpa [hs] using ha)]
      exact hs

/-- Every vertex is on the successor orbit of one of the finitely many
seed vertices.  The seed set may contain redundant elements. -/
theorem reachable_from_seed (A : Set ℕ) (F : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a) :
    ∀ a ∈ A, ∃ f ∈ F, ∃ k, (successor A)^[k] f = a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    rcases hseed a ha with hf | ⟨b,hb,c,hc,hs⟩
    · exact ⟨a,hf,0,by simp⟩
    · by_cases hcb : c ≤ b
      · have hb_lt : b < a := by have := hpos c hc; omega
        obtain ⟨f,hf,k,hk⟩ := ih b hb_lt hb
        refine ⟨f,hf,k+1,?_⟩
        rw [Function.iterate_succ_apply', hk,
          successor_eq_add A hpos hcap b c hb hc hcb (by simpa [hs] using ha)]
        exact hs
      · have hbc : b ≤ c := by omega
        have hc_lt : c < a := by have := hpos b hb; omega
        obtain ⟨f,hf,k,hk⟩ := ih c hc_lt hc
        have hs' : c+b=a := by omega
        refine ⟨f,hf,k+1,?_⟩
        rw [Function.iterate_succ_apply', hk, successor_eq_add A hpos hcap c b hc hb hbc (by simpa [hs'] using ha)]
        exact hs'

/-- A single deterministic orbit has at most one fixed point. -/
lemma fixed_iterates_equal (f : ℕ → ℕ) (s i j x y : ℕ)
    (hi : f^[i] s=x) (hj : f^[j] s=y) (hx : f x=x) (hy : f y=y) : x=y := by
  by_cases h : i ≤ j
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.add_comm, Function.iterate_add_apply, hi, Function.iterate_fixed hx] at hj
    exact hj
  · have h' : j ≤ i := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'
    rw [hk, Nat.add_comm, Function.iterate_add_apply, hj, Function.iterate_fixed hy] at hi
    exact hi.symm

/-- Above the threshold, the number of terminals is at most the number
of enlarged seeds, even under an eventual cap. -/
theorem large_terminal_card_le_seeds (A : Set ℕ) (T : ℕ) (F V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a)
    (hV : ∀ a ∈ V, T ≤ a ∧ a ∈ A ∧ Terminal A a) : V.card ≤ F.card := by
  classical
  have hex : ∀ x, ∃ f, ∃ k, x ∈ V → f ∈ F ∧ (successor A)^[k] f = x := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨f,hf,k,hk⟩ := reachable_from_large_seed A T F hpos hcap hseed
        x (hV x hx).2.1 (hV x hx).1
      exact ⟨f,k,fun _ => ⟨hf,hk⟩⟩
    · exact ⟨0,0,fun hh => False.elim (hx hh)⟩
  choose f k hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (hf x hx).1
  · intro x hx y hy he
    have hfx : (successor A)^[k x] (f x) = x := (hf x hx).2
    have hfy : (successor A)^[k y] (f x) = y := by simpa [he] using (hf y hy).2
    exact fixed_iterates_equal (successor A) (f x) (k x) (k y) x y hfx hfy
      (successor_terminal A x (hV x hx).2.2) (successor_terminal A y (hV y hy).2.2)

/-- There are at most as many terminal vertices as seeds, even if `A`
is infinite.  `V` is an arbitrary finite set of terminals. -/
theorem terminal_card_le_seeds (A : Set ℕ) (F V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a)
    (hV : ∀ a ∈ V, a ∈ A ∧ Terminal A a) : V.card ≤ F.card := by
  classical
  have hex : ∀ x, ∃ f, ∃ k, x ∈ V → f ∈ F ∧ (successor A)^[k] f = x := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨f,hf,k,hk⟩ := reachable_from_seed A F hpos hcap hseed x (hV x hx).1
      exact ⟨f,k,fun _ => ⟨hf,hk⟩⟩
    · exact ⟨0,0,fun hh => False.elim (hx hh)⟩
  choose f k hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (hf x hx).1
  · intro x hx y hy he
    have hfx : (successor A)^[k x] (f x) = x := (hf x hx).2
    have hfy : (successor A)^[k y] (f x) = y := by simpa [he] using (hf y hy).2
    exact fixed_iterates_equal (successor A) (f x) (k x) (k y) x y hfx hfy
      (successor_terminal A x (hV x hx).2) (successor_terminal A y (hV y hy).2)

/-- For any finite family of forward edges whose smaller summand is a
terminal vertex, there are at most twice as many edges as seeds.  The bound
is uniform over the chosen family. -/
theorem exceptional_edges_le_twice_seeds (A : Set ℕ) (F : Finset ℕ)
    (E : Finset (ℕ × ℕ))
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a)
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ Terminal A e.2 ∧ e.1+e.2 ∈ A) :
    E.card ≤ 2*F.card := by
  classical
  let C := E.image Prod.snd
  have hC : ∀ c ∈ C, c ∈ A ∧ Terminal A c := by
    intro c hc
    obtain ⟨⟨b,d⟩,hbd,hde⟩ := Finset.mem_image.mp hc
    change d=c at hde
    have h := hE (b,d) hbd
    simpa [hde] using And.intro h.2.1 h.2.2.1
  have hCcard : C.card ≤ F.card := terminal_card_le_seeds A F C hpos hcap hseed hC
  have hEcard : E.card ≤ 2*C.card := by
    change E.card ≤ 2*(E.image Prod.snd).card
    apply Finset.card_le_mul_card_image E 2
    intro c hc
    let Q := E.filter (fun e => e.2=c)
    let V := Q.image Prod.fst
    have hQV : Q.card ≤ V.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e he
        exact Finset.mem_image.mpr ⟨e,he,rfl⟩
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        apply Prod.ext
        · exact he
        · simp [ha',hb']
    have hcA : c ∈ A := (hC c hc).1
    have hV : ∀ b ∈ V, b ∈ A ∧ b+c ∈ A := by
      intro b hb
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hb
      have he' := Finset.mem_filter.mp he
      have h := hE e he'.1
      change e.1=b at heq
      simpa [heq,he'.2] using And.intro h.1 h.2.2.2
    change Q.card ≤ 2
    exact hQV.trans (partner_fiber_card_le_two A hcap c (hpos c hcA) V hV)
  exact hEcard.trans (Nat.mul_le_mul_left 2 hCcard)

/-- Under an eventual cap, any finite family of edges based above `T`
whose smaller partner is terminal has cardinal at most `2*(|F|+T)`.
Here `F` is an enlarged seed family as in `reachable_from_large_seed`. -/
theorem exceptional_edges_eventually (A : Set ℕ) (T : ℕ) (F : Finset ℕ)
    (E : Finset (ℕ × ℕ)) (hpos : ∀ x ∈ A, 0 < x)
    (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a)
    (hE : ∀ e ∈ E, T ≤ e.1 ∧ e.1 ∈ A ∧ e.2 ∈ A ∧
      Terminal A e.2 ∧ e.1+e.2 ∈ A) : E.card ≤ 2*(F.card+T) := by
  classical
  let C := E.image Prod.snd
  have hC : ∀ c ∈ C, c ∈ A ∧ Terminal A c := by
    intro c hc
    obtain ⟨⟨b,d⟩,hbd,hde⟩ := Finset.mem_image.mp hc
    change d=c at hde
    have h := hE (b,d) hbd
    simpa [hde] using And.intro h.2.2.1 h.2.2.2.1
  let C0 := C.filter (fun c => c < T)
  let C1 := C.filter (fun c => ¬ c < T)
  have hC0 : C0.card ≤ T := by
    have hsub : C0 ⊆ Finset.range T := by
      intro c hc
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
    simpa using Finset.card_le_card hsub
  have hC1 : C1.card ≤ F.card := by
    apply large_terminal_card_le_seeds A T F C1 hpos hcap hseed
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have h := hC c hc'.1
    exact ⟨by omega,h.1,h.2⟩
  have hpart : C0.card+C1.card=C.card := by
    simpa [C0,C1] using (Finset.card_filter_add_card_filter_not (s := C) (fun c => c<T))
  have hCcard : C.card ≤ F.card+T := by omega
  have hEcard : E.card ≤ 2*C.card := by
    change E.card ≤ 2*(E.image Prod.snd).card
    apply Finset.card_le_mul_card_image E 2
    intro c hc
    let Q := E.filter (fun e => e.2=c)
    let V := Q.image Prod.fst
    have hQV : Q.card ≤ V.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e he
        exact Finset.mem_image.mpr ⟨e,he,rfl⟩
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        apply Prod.ext
        · exact he
        · simp [ha',hb']
    have hcA : c ∈ A := (hC c hc).1
    have hV : ∀ b ∈ V, T ≤ b ∧ b ∈ A ∧ b+c ∈ A := by
      intro b hb
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hb
      have he' := Finset.mem_filter.mp he
      have h := hE e he'.1
      change e.1=b at heq
      simpa [heq,he'.2] using And.intro h.1 (And.intro h.2.1 h.2.2.2.2)
    change Q.card ≤ 2
    exact hQV.trans (large_partner_fiber_eventually A T hcap c (hpos c hcA) V hV)
  exact hEcard.trans (Nat.mul_le_mul_left 2 hCcard)

/-- At a fixed target, at most `K²` ordered triples can be grouped as
`(x+y)+z` with the intermediate sum `x+y` in `A`.  The finite set may be
any subfamily of the actual triples. -/
theorem grouped_triples_le (A : Set ℕ) (n K : ℕ)
    (hcap : ∀ t, sumRep A t ≤ K) (V : Finset (ℕ × ℕ × ℕ))
    (hV : ∀ t ∈ V, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
      t.1+t.2.1+t.2.2=n ∧ t.1+t.2.1 ∈ A) : V.card ≤ K*K := by
  classical
  let phi : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1+t.2.1,t.2.2)
  let P := V.image phi
  have hP : P ⊆ Erdos28DifferenceDescent.reps A n := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    have h := hV t ht
    apply (Erdos28DifferenceDescent.mem_reps A n (t.1+t.2.1) t.2.2).mpr
    exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
  have hPcard : P.card ≤ K := by
    calc
      P.card ≤ (Erdos28DifferenceDescent.reps A n).card := Finset.card_le_card hP
      _ = sumRep A n := Erdos28DifferenceDescent.reps_card A n
      _ ≤ K := hcap n
  have hVcard : V.card ≤ K*P.card := by
    change V.card ≤ K*(V.image phi).card
    apply Finset.card_le_mul_card_image V K
    intro p hp
    let Q := V.filter (fun t => phi t = p)
    let psi : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1,t.2.1)
    have hQR : Q.card ≤ (Erdos28DifferenceDescent.reps A p.1).card := by
      apply Finset.card_le_card_of_injOn psi
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have hv := hV t ht'.1
        have hs : t.1+t.2.1=p.1 := by
          have := congrArg Prod.fst ht'.2
          simpa [phi] using this
        exact (Erdos28DifferenceDescent.mem_reps A p.1 t.1 t.2.1).mpr
          ⟨hs,hv.1,hv.2.1⟩
      · intro t ht u hu he
        have he1 : t.1=u.1 := by
          have h := congrArg Prod.fst he
          simpa [psi] using h
        have he2 : t.2.1=u.2.1 := by
          have h := congrArg Prod.snd he
          simpa [psi] using h
        have hphi : phi t = phi u :=
          (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm
        have he3 : t.2.2=u.2.2 := by
          have := congrArg Prod.snd hphi
          simpa [phi] using this
        exact Prod.ext he1 (Prod.ext he2 he3)
    change Q.card ≤ K
    exact hQR.trans (by simpa [Erdos28DifferenceDescent.reps_card] using hcap p.1)
  exact hVcard.trans (Nat.mul_le_mul_left K hPcard)

/-- The number of ordered triples having at least one internal two-sum in
`A` is at most `3K²`, independently of whether their total is in `A`. -/
theorem regroupable_triples_le (A : Set ℕ) (n K : ℕ)
    (hcap : ∀ t, sumRep A t ≤ K) (V : Finset (ℕ × ℕ × ℕ))
    (hV : ∀ t ∈ V, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
      t.1+t.2.1+t.2.2=n ∧
      (t.1+t.2.1 ∈ A ∨ t.1+t.2.2 ∈ A ∨ t.2.1+t.2.2 ∈ A)) :
    V.card ≤ 3*(K*K) := by
  classical
  let V12 := V.filter (fun t => t.1+t.2.1 ∈ A)
  let V13 := V.filter (fun t => t.1+t.2.2 ∈ A)
  let V23 := V.filter (fun t => t.2.1+t.2.2 ∈ A)
  have h12 : V12.card ≤ K*K := by
    apply grouped_triples_le A n K hcap V12
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have h := hV t ht'.1
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ht'.2⟩
  let s13 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1,t.2.2,t.2.1)
  have h13inj : Function.Injective s13 := by
    have hleft : Function.LeftInverse s13 s13 := by
      intro t
      rcases t with ⟨x,y,z⟩
      rfl
    exact hleft.injective
  have h13 : V13.card ≤ K*K := by
    have hcard : (V13.image s13).card = V13.card := Finset.card_image_of_injective _ h13inj
    rw [← hcard]
    apply grouped_triples_le A n K hcap (V13.image s13)
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    have hu' := Finset.mem_filter.mp hu
    have h := hV u hu'.1
    dsimp [s13]
    refine ⟨h.1,h.2.2.1,h.2.1,?_,hu'.2⟩
    omega
  let s23 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.1,t.2.2,t.1)
  let back : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.2,t.1,t.2.1)
  have h23inj : Function.Injective s23 := by
    have hleft : Function.LeftInverse back s23 := by
      intro t
      rcases t with ⟨x,y,z⟩
      rfl
    exact hleft.injective
  have h23 : V23.card ≤ K*K := by
    have hcard : (V23.image s23).card = V23.card := Finset.card_image_of_injective _ h23inj
    rw [← hcard]
    apply grouped_triples_le A n K hcap (V23.image s23)
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    have hu' := Finset.mem_filter.mp hu
    have h := hV u hu'.1
    dsimp [s23]
    refine ⟨h.2.1,h.2.2.1,h.1,?_,hu'.2⟩
    omega
  have hsub : V ⊆ V12 ∪ V13 ∪ V23 := by
    intro t ht
    have h := (hV t ht).2.2.2.2
    simp only [Finset.mem_union, V12, V13, V23, Finset.mem_filter]
    rcases h with h | h | h
    · exact Or.inl (Or.inl ⟨ht,h⟩)
    · exact Or.inl (Or.inr ⟨ht,h⟩)
    · exact Or.inr ⟨ht,h⟩
  have hc : V.card ≤ V12.card+V13.card+V23.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (V12 ∪ V13) V23
    have h3 := Finset.card_union_le V12 V13
    omega
  omega

/-- If every source in `Y` has a two-sum complement at `n`, all but at most
`3K²` sources can be paired with a triple having no intermediate two-sum
in `A`.  No basis or density hypothesis is needed for this finite lemma. -/
theorem many_nonregroupable_triples (A : Set ℕ) (n K : ℕ)
    (hcap : ∀ t, sumRep A t ≤ K) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, y ∈ A)
    (hcover : ∀ y ∈ Y, ∃ u ∈ A, ∃ v ∈ A, y+u+v=n) :
    ∃ G : Finset (ℕ × ℕ × ℕ), Y.card ≤ 3*(K*K)+G.card ∧
      ∀ t ∈ G, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
        t.1+t.2.1+t.2.2=n ∧
        t.1+t.2.1 ∉ A ∧ t.1+t.2.2 ∉ A ∧ t.2.1+t.2.2 ∉ A := by
  classical
  have hex : ∀ y, ∃ u v, y ∈ Y → u ∈ A ∧ v ∈ A ∧ y+u+v=n := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨u,hu,v,hv,hs⟩ := hcover y hy
      exact ⟨u,v,fun _ => ⟨hu,hv,hs⟩⟩
    · exact ⟨0,0,fun h => False.elim (hy h)⟩
  choose u v hu using hex
  let phi : ℕ → ℕ × ℕ × ℕ := fun y => (y,u y,v y)
  let V := Y.image phi
  have hinj : Function.Injective phi := by
    intro a b he
    have h := congrArg Prod.fst he
    simpa [phi] using h
  have hVcard : V.card = Y.card := Finset.card_image_of_injective _ hinj
  have hv : ∀ t ∈ V, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
      t.1+t.2.1+t.2.2=n := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hh := hu y hy
    exact ⟨hY y hy,hh.1,hh.2.1,hh.2.2⟩
  let Bad (t : ℕ × ℕ × ℕ) : Prop :=
    t.1+t.2.1 ∈ A ∨ t.1+t.2.2 ∈ A ∨ t.2.1+t.2.2 ∈ A
  let B := V.filter Bad
  let G := V.filter (fun t => ¬ Bad t)
  have hB : B.card ≤ 3*(K*K) := by
    apply regroupable_triples_le A n K hcap B
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    exact ⟨(hv t ht'.1).1,(hv t ht'.1).2.1,(hv t ht'.1).2.2.1,
      (hv t ht'.1).2.2.2,ht'.2⟩
  have hpart : B.card+G.card=V.card := by
    simpa [B,G] using (Finset.card_filter_add_card_filter_not (s := V) Bad)
  refine ⟨G,?_,?_⟩
  · omega
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have hh := hv t ht'.1
    have hn : ¬ (t.1+t.2.1 ∈ A ∨ t.1+t.2.2 ∈ A ∨ t.2.1+t.2.2 ∈ A) := ht'.2
    push Not at hn
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,hn.1,hn.2.1,hn.2.2⟩

#print axioms partners_consecutive
#print axioms offdiag_unique_at
#print axioms partners_consecutive_at
#print axioms unique_larger_successor_eventually
#print axioms large_partner_fiber_eventually
#print axioms nonterminal_step_grows_eventually
#print axioms seed_enlargement
#print axioms reachable_from_large_seed
#print axioms large_terminal_card_le_seeds
#print axioms exceptional_edges_eventually
#print axioms no_three_partners
#print axioms partner_fiber_card_le_two
#print axioms unique_larger_successor
#print axioms nonterminal_step_grows
#print axioms reachable_from_seed
#print axioms terminal_card_le_seeds
#print axioms exceptional_edges_le_twice_seeds
#print axioms grouped_triples_le
#print axioms regroupable_triples_le
#print axioms many_nonregroupable_triples

end Erdos28Ancestry
