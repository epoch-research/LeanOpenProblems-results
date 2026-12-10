import Submission.ESSmallModel
import Submission.ESUpperChart
import Submission.ESLowerBase

/-! # A rooted signotope from a planar set

Choose a leftmost point `o` in a generic shear chart. Write `x,y` for
coordinates relative to `o`. The other points have `x > 0`; order them by
`y/x`. In coordinates `(y/x, 1/x)` their turns have the original signs,
since we have divided each row of the homogeneous determinant by a positive
number and cyclically permuted its columns. Thus we need the packet rule
only for ordinary graphs in increasing abscissa order. There is no need to
map back any convex hull under a projectivity.
-/

open EuclideanGeometry ES107Upper ES107Lower

namespace ES107Small

noncomputable def positive (a : ℝ) : Bool := decide (0 < a)

noncomputable def signs {N : ℕ} (p : Fin N → ℝ²) : Table N :=
  fun i j k => positive (turn (p i) (p j) (p k))

/-- Nonzero determinant on distinct members of a set in general position. -/
theorem turn_ne {P : Finset ℝ²} (h : NonTrilinear (P : Set ℝ²)) {a b c : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    turn a b c ≠ 0 := by
  intro hd
  apply h ha hb hc hab hbc hac
  have ham : a ∈ ({a,b,c} : Set ℝ²) := by simp
  apply (collinear_iff_of_mem ham).2
  refine ⟨b-a, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | hp
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  rcases Set.mem_singleton_iff.mp hp with rfl
  unfold turn at hd
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro he
      apply hab (PiLp.ext fun i => ?_)
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> linarith
    refine ⟨(p 1-a 1)/(b 1-a 1), PiLp.ext fun i => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    · rw [h0, mul_zero, zero_add]
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
      exact sub_eq_zero.mp (hd.resolve_left h1)
    · field_simp [h1]; ring
  · refine ⟨(p 0-a 0)/(b 0-a 0), PiLp.ext fun i => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    · field_simp [h0]; ring
    · field_simp [h0]; linear_combination hd

private noncomputable def area {α : Type*} (x y : α → ℝ) (a b c : α) :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

private lemma middle {u v w p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : r*v = p*u + q*w) (hs : positive u = positive w) : positive v = positive u := by
  have he := decide_eq_decide.mp hs
  apply decide_eq_decide.mpr
  by_cases hu : 0 < u
  · have hv : 0 < v := pos_of_mul_pos_right (h ▸ add_pos (mul_pos hp hu) (mul_pos hq (he.mp hu))) hr.le
    simp [hu, hv]
  · have hw := le_of_not_gt (mt he.mpr hu)
    have hv := nonpos_of_mul_nonpos_right (h ▸ add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hu)) (mul_nonpos_of_nonneg_of_nonpos hq.le hw)) hr
    simp [hu, not_lt.mpr hv]

private lemma packet_of_between : ∀ a b c d : Bool,
    (a = c → b = a) → (b = d → c = b) → (a = d → b = a) → Packet a b c d := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> unfold Packet <;> decide

private lemma packet_area {α : Type*} (x y : α → ℝ) {a b c d : α}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    let s := fun i j k => positive (area x y i j k)
    Packet (s a b c) (s a b d) (s a c d) (s b c d) := by
  dsimp only
  let A := area x y a b c; let B := area x y a b d
  let C := area x y a c d; let D := area x y b c d
  have h₁ : positive A = positive C → positive B = positive A :=
    middle (sub_pos.mpr (hab.trans (hbc.trans hcd))) (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
      (by dsimp [A,B,C,area]; ring)
  have h₂ : positive B = positive D → positive C = positive B :=
    middle (sub_pos.mpr hcd) (sub_pos.mpr (hab.trans (hbc.trans hcd))) (sub_pos.mpr (hbc.trans hcd))
      (by dsimp [B,C,D,area]; ring)
  have h₃ : positive A = positive D → positive B = positive A :=
    middle (sub_pos.mpr (hbc.trans hcd)) (sub_pos.mpr hab) (sub_pos.mpr hbc)
      (by dsimp [A,B,D,area]; ring)
  exact packet_of_between _ _ _ _ h₁ h₂ h₃

private lemma radial_area {α : Type*} (x y : α → ℝ) {a b c : α}
    (ha : 0 < x a) (hb : 0 < x b) (hc : 0 < x c) :
    positive (area x y a b c) = positive (area (fun p => y p / x p) (fun p => 1 / x p) a b c) := by
  have e : area x y a b c = x a * x b * x c * area (fun p => y p / x p) (fun p => 1 / x p) a b c := by
    simp only [area]; field_simp; ring
  apply decide_eq_decide.mpr
  rw [e, mul_pos_iff_of_pos_left (mul_pos (mul_pos ha hb) hc)]

/-- A sorted enumeration by any injective real key. -/
private lemma enumerate {N : ℕ} (Q : Finset ℝ²) (hc : Q.card = N) (u : ℝ² → ℝ)
    (hu : (Q : Set ℝ²).InjOn u) : ∃ f : Fin N ↪ ℝ², (∀ i, f i ∈ Q) ∧ StrictMono (u ∘ f) := by
  classical
  let _ : LinearOrder Q := LinearOrder.lift' (fun p : Q => u p) (fun a b h => Subtype.ext (hu a.2 b.2 h))
  let e := Fintype.orderIsoFinOfCardEq Q (Fintype.card_coe Q |>.trans hc)
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => (e i).2, e.strictMono⟩

/-- Every real input admits a single global labeling satisfying the rooted packet constraints. -/
theorem exists_rooted_signotope {N : ℕ} (P : Finset ℝ²) (hc : P.card = N+1)
    (hp : NonTrilinear (P : Set ℝ²)) : ∃ p : Fin (N+1) ↪ ℝ²,
      (∀ i, p i ∈ P) ∧ Signotope (signs p) ∧ Rooted (signs p) := by
  classical
  obtain ⟨t, ht⟩ := exists_abscissa P
  obtain ⟨o, ho, hmin⟩ := P.exists_min_image (abscissa t) (Finset.card_pos.mp (by omega))
  let Q := P.erase o
  let x := fun p => abscissa t p - abscissa t o
  let y := fun p : ℝ² => p 1 - o 1
  let u := fun p => y p / x p
  have xpos (p) (h : p ∈ Q) : 0 < x p := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
    exact sub_pos.mpr ((hmin p hm).lt_of_ne (fun e => hne (ht hm ho e.symm)))
  have ar (a b c) : turn a b c = area x y a b c := by
    change _ = area (fun p : ℝ² => (p 0+t*p 1)-(o 0+t*o 1)) y a b c
    dsimp [area, y, turn]; ring
  have rootArea (b c) (hb : b ∈ Q) (hc : c ∈ Q) : turn o b c = x b * x c * (u c - u b) := by
    rw [ar]; simp only [area, u, show x o = 0 by simp [x], show y o = 0 by simp [y], sub_zero]
    field_simp [(xpos b hb).ne', (xpos c hc).ne']
  have hu : (Q : Set ℝ²).InjOn u := by
    intro b hb c hcm h
    by_contra hne
    have hB := Finset.mem_erase.mp hb; have hC := Finset.mem_erase.mp hcm
    apply turn_ne hp ho hB.2 hC.2 hB.1.symm hne hC.1.symm
    rw [rootArea b c hb hcm, h, sub_self, mul_zero]
  obtain ⟨f, hf, hmono⟩ := enumerate (N := N) Q (by simp [Q, Finset.card_erase_of_mem ho, hc]) u hu
  let pts : Fin (N+1) → ℝ² := Fin.cons o (f : Fin N → ℝ²)
  have hi : Function.Injective pts := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [pts, Fin.cons_zero, Fin.cons_succ]
    · simp
    · exact fun e => ((Finset.mem_erase.mp (hf _)).1 e.symm).elim
    · exact fun e => ((Finset.mem_erase.mp (hf _)).1 e).elim
    · exact fun e => congrArg Fin.succ (f.injective e)
  let p : Fin (N+1) ↪ ℝ² := ⟨pts, hi⟩
  have root (i j : Fin N) (hij : i < j) : signs p 0 i.succ j.succ = true := by
    change positive (turn o (f i) (f j)) = true
    rw [rootArea _ _ (hf i) (hf j)]
    exact decide_eq_true (mul_pos (mul_pos (xpos _ (hf i)) (xpos _ (hf j))) (sub_pos.mpr (hmono hij)))
  have tail (i j k : Fin N) : signs p i.succ j.succ k.succ =
      positive (area u (fun q => 1 / x q) (f i) (f j) (f k)) := by
    change positive (turn (f i) (f j) (f k)) = _
    rw [ar]; exact radial_area x y (xpos _ (hf i)) (xpos _ (hf j)) (xpos _ (hf k))
  refine ⟨p, Fin.cases ho (fun i => (Finset.mem_erase.mp (hf i)).2), ?_, ?_⟩
  · intro a b c d hab hbc hcd
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le a).trans_lt hab))
    obtain ⟨c,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hbc))
    obtain ⟨d,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hcd))
    replace hbc := Fin.succ_lt_succ_iff.mp hbc; replace hcd := Fin.succ_lt_succ_iff.mp hcd
    cases a using Fin.cases with
    | zero =>
      rw [root b c hbc, root b d (hbc.trans hcd), root c d hcd]
      cases signs p b.succ c.succ d.succ <;> simp [Packet]
    | succ a =>
      simp only [tail]
      exact packet_area u _ (hmono (Fin.succ_lt_succ_iff.mp hab)) (hmono hbc) (hmono hcd)
  · intro a b c ha hab hbc
    obtain rfl : a = 0 := Fin.ext ha
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt hab)
    obtain ⟨c,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (hab.trans hbc))
    exact root b c (Fin.succ_lt_succ_iff.mp hbc)

end ES107Small
