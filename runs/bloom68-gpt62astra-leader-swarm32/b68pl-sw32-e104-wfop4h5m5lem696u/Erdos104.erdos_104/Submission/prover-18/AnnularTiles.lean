import Submission.AnnularPhase
import Submission.CornerWindow

/-! From a finite annulus catalogue with bounded overlap to repeated coplanar score tiles. -/

namespace Erdos104.AnnularTiles

open AnnularPhase Finset Polynomial Classical

noncomputable section

/-- An annulus with endpoints included in the small window; the guard annulus is open. -/
structure Window where
  o : ℂ
  r : ℝ
  R : ℝ
  pos : 0 < r
  le : r ≤ R

namespace Window
variable (w : Window)
def contains (z : ℂ) := w.r ≤ ‖z-w.o‖ ∧ ‖z-w.o‖ ≤ w.R
def guard (D : ℕ) (z : ℂ) := w.r/expand D < ‖z-w.o‖ ∧ ‖z-w.o‖ < w.R*expand D
end Window

private lemma margin_gt (D : ℕ) : 1 < margin D := by
  have h : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
  unfold margin; linarith

private lemma slot_ge (D j : ℕ) : 1 ≤ slot (margin D) j :=
  one_le_pow₀ (one_le_pow₀ (margin_gt D).le)

private lemma inner_guard (w : Window) {D : ℕ} (t : Trial D) :
    w.guard D (w.o+innerRad t.1 w.r*t.2.2.1) := by
  have hm := margin_gt D
  have hs := slot_ge D t.1.val
  have hs0 : 0 < slot (margin D) t.1.val := by linarith
  have hs' : slot (margin D) t.1.val ≤ slot (margin D) (2*D) :=
    pow_le_pow_right₀ (one_le_pow₀ hm.le) (by have := t.1.isLt; omega)
  have he : slot (margin D) t.1.val < expand D := hs'.trans_lt
    (lt_mul_of_one_lt_left (zero_lt_one.trans_le (slot_ge _ _)) hm)
  have hx := w.pos
  have h1 : 0 < innerRad t.1 w.r := div_pos hx hs0
  have h2 : w.r / expand D < innerRad t.1 w.r := div_lt_div_of_pos_left hx hs0 he
  have h3 : innerRad t.1 w.r ≤ w.r := div_le_self hx.le hs
  have h4 : w.R < w.R*expand D := lt_mul_of_one_lt_right (hx.trans_le w.le) (hs.trans_lt he)
  simpa only [Window.guard, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h1,Circle.norm_coe,mul_one] using And.intro h2 (h3.trans_lt (w.le.trans_lt h4))

/-- Critical coordinates for a candidate include both denominator root sets. This even
handles comparisons between two different presentations of the *same* rational function,
without a denominator guard at unrelated pairs. -/
def critical (a b : Score) : Finset ℂ :=
  a.Q.roots.toFinset ∪ b.Q.roots.toFinset ∪ (a.N b).roots.toFinset

private lemma roots_card (p : ℂ[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  p.roots.toFinset_card_le.trans (card_roots' _)

lemma critical_card {a b : Score} {d : ℕ} (ha : a.complexity d) (hb : b.complexity d) :
    (critical a b).card ≤ 4*d := by
  have h₁ := (roots_card _).trans ha.2
  have h₂ := (roots_card _).trans hb.2
  have h₃ := (roots_card _).trans (a.N_degree b ha hb)
  unfold critical
  grw [card_union_le,card_union_le]; omega

private lemma guarded {a : Score} {D : ℕ} {w : Window} (hc : a.Clear D w.o w.r w.R)
    {z : ℂ} (hz : w.guard D z) : a.Q.eval z ≠ 0 := by
  intro he
  exact (hc _ ((mem_roots a.Q_ne).mpr he)).elim (not_le.mpr hz.1) (not_le.mpr hz.2)

private lemma guarded_eq {a b : Score} {z : ℂ} (ha : a.Q.eval z ≠ 0) (hb : b.Q.eval z ≠ 0) :
    (a.N b).eval z = 0 ↔ a.eval z = b.eval z := by
  simp only [Score.N,Polynomial.eval_sub, Polynomial.eval_mul,Score.eval,sub_eq_zero,div_eq_div_iff ha hb]

private lemma bad_clear {a : Score} {D : ℕ} {w : Window} (hn : ¬a.Clear D w.o w.r w.R) :
    ∃ z∈a.Q.roots.toFinset, w.guard D z := by
  simp only [Score.Clear,not_forall,not_or,not_le] at hn
  obtain ⟨z,hz,h⟩ := hn
  exact ⟨z,by simpa using hz,h⟩

lemma candidate {a b : Score} {d : ℕ} (ha : a.complexity d) (hb : b.complexity d)
    (w : Window) (t : Trial (2*d)) (h : Score.Above (a.ranks w.o w.r w.R t) (b.ranks w.o w.r w.R t)) :
    ∃ z∈critical a b, w.guard (2*d) z := by
  classical
  by_cases ca : a.Clear (2*d) w.o w.r w.R
  · by_cases cb : b.Clear (2*d) w.o w.r w.R
    · by_cases hn : a.N b ≠ 0
      · obtain ⟨z,hi,ho,he⟩ := (a.window b ha hb hn w.pos w.le ca cb).2 t h
        have hz : w.guard (2*d) z := ⟨hi,ho⟩
        refine ⟨z,mem_union_right _ ?_,hz⟩
        exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((guarded_eq (guarded ca hz) (guarded cb hz)).mpr he))
      · have hg := inner_guard w t
        have he := (guarded_eq (guarded ca hg) (guarded cb hg)).mp (by simp [not_ne_iff.mp hn])
        have H := h.1
        simp only [Score.ranks,he,lt_self_iff_false] at H
    · obtain ⟨z,hz,hg⟩ := bad_clear cb
      exact ⟨z,mem_union_left _ (mem_union_right _ hz),hg⟩
  · obtain ⟨z,hz,hg⟩ := bad_clear ca
    exact ⟨z,mem_union_left _ (mem_union_left _ hz),hg⟩

/-- Window count from a finite obstruction list and an overlap cap at each point. -/
lemma hits_le {W : Type*} [DecidableEq W] (J : Finset W) (w : W → Window) (P : Finset ℂ)
    {D s : ℕ} (ply : ∀ z, (J.filter fun i => (w i).guard D z).card ≤ s) :
    (J.filter fun i => ∃ z∈P, (w i).guard D z).card ≤ P.card * s := by
  classical
  have h : J.filter (fun i => ∃ z∈P, (w i).guard D z) ⊆ P.biUnion (fun z => J.filter fun i => (w i).guard D z) := by
    intro i hi
    obtain ⟨hJ,z,hz,hg⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hJ,hg⟩⟩
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ (fun z _ => ply z))

variable {A B C E W : Type*}

private lemma transpose (S : Finset W) (T : Finset A) (P : W → A → Prop) [∀ j i, Decidable (P j i)] :
    (∑ j∈S, (T.filter (P j)).card) = ∑ i∈T, (S.filter (fun j => P j i)).card := by
  simp only [card_filter]; exact sum_comm

/-- A score can be unusable because of a denominator root on at most `s*d` windows. -/
lemma dirty_budget [DecidableEq W] (J : Finset W) (w : W → Window) {d s : ℕ}
    (ply : ∀ z, (J.filter fun i => (w i).guard (2*d) z).card ≤ s)
    (I : Finset A) (f : A → Score) (deg : ∀ i∈I, (f i).complexity d) :
    ∑ j∈J, (I.filter fun i => ¬(f i).Clear (2*d) (w j).o (w j).r (w j).R).card ≤ I.card * (d*s) := by
  classical
  rw [transpose J I (fun j i => ¬(f i).Clear (2*d) (w j).o (w j).r (w j).R)]
  calc
    _ ≤ ∑ _i∈I, d*s := by
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ ((hits_le J w (f i).Q.roots.toFinset ply).trans (Nat.mul_le_mul_right s ((roots_card _).trans (deg _ hi).2)))
      exact card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,bad_clear (mem_filter.mp hj).2⟩
    _ = _ := by simp

/-- Pairwise unary obstruction lists determine a trial-independent upper bound for
all query depths on all windows. -/
def hints (B₀ : Finset B) (g : B → Score) (d : ℕ) (w : Window) (f : Score) :=
  B₀.filter fun b => ∃ z∈critical f (g b), w.guard (2*d) z

lemma hint_budget [DecidableEq W] (J : Finset W) (w : W → Window) {d s : ℕ}
    (ply : ∀ z, (J.filter fun i => (w i).guard (2*d) z).card ≤ s)
    (A₀ : Finset A) (B₀ : Finset B) (f : A → Score) (g : B → Score)
    (ha : ∀ a∈A₀, (f a).complexity d) (hb : ∀ b∈B₀, (g b).complexity d) :
    ∑ j∈J, ∑ a∈A₀, (hints B₀ g d (w j) (f a)).card ≤ A₀.card * B₀.card * (4*d*s) := by
  classical
  rw [sum_comm,mul_assoc]
  suffices H : ∀ a∈A₀, ∑ j∈J, (hints B₀ g d (w j) (f a)).card ≤ B₀.card * (4*d*s) by
    simpa using sum_le_sum H
  intro a ha'
  unfold hints
  rw [transpose J B₀ (fun j b => ∃ z∈critical (f a) (g b), (w j).guard (2*d) z)]
  suffices H : ∀ b∈B₀, (J.filter fun j => ∃ z∈critical (f a) (g b), (w j).guard (2*d) z).card ≤ 4*d*s by
    simpa using sum_le_sum H
  intro b hb'
  exact (hits_le J w _ ply).trans (Nat.mul_le_mul_right s (critical_card (ha _ ha') (hb _ hb')))

private lemma deep_budget {I : Type*} (J : Finset W) (S : Finset A) (H : W → A → Finset I) (h : ℕ) :
    h*(∑ j∈J, (S.filter fun i => h < (H j i).card).card) ≤ ∑ j∈J, ∑ i∈S, (H j i).card := by
  simp only [card_filter,mul_sum]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ => by split_ifs <;> simp [*]; omega

private lemma removed_le [Fintype A] [DecidableEq A] (X : Finset E) (a : E → A)
    (bad : A → Prop) [DecidablePred bad] {M : ℕ} (cap : ∀ i, (X.filter fun e => a e=i).card ≤ M) :
    (X.filter fun e => bad (a e)).card ≤ (univ.filter bad).card*M := by
  have H := sum_le_sum (s:=univ.filter bad) (fun i _ => cap i)
  rw [sum_card_fiberwise_eq_card_filter] at H
  simpa using H

/-- All markings and scores are for actual labels. `X j` is the collection over the
`j`th level catalogue. No uniqueness across different catalogues is required. -/
structure Deck (A B E W : Type*) where
  win : W → Window
  X : W → Finset E
  row : E → A
  col : E → B
  pos : E → ℂ
  f : A → Score
  g : B → Score

namespace Deck
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq W]
variable (D : Deck A B E W)

def Good (j : W) (e : E) := (D.win j).contains (D.pos e) ∧
  (D.f (D.row e)).N (D.g (D.col e)) ≠ 0 ∧ (D.f (D.row e)).eval (D.pos e) = (D.g (D.col e)).eval (D.pos e)

def q {d : ℕ} (j : W) (t : Trial (2*d)) (a : A) := (D.f a).ranks (D.win j).o (D.win j).r (D.win j).R t

def g' {d : ℕ} (j : W) (t : Trial (2*d)) (b : B) := (D.g b).ranks (D.win j).o (D.win j).r (D.win j).R t

def L (d : ℕ) (j : W) (a : A) := hints univ D.g d (D.win j) (D.f a)

def kept {d : ℕ} (h : ℕ) (j : W) (t : Trial (2*d)) :=
  (D.X j).filter fun e => (D.L d j (D.row e)).card ≤ h ∧ Score.Above (D.q j t (D.row e)) (D.g' j t (D.col e))

private abbrev dirty (w : Window) (f : Score) (d : ℕ) := ¬f.Clear (2*d) w.o w.r w.R

omit [DecidableEq W] in
private lemma local_loss {d h M : ℕ} (j : W)
    (df : ∀ i, (D.f i).complexity d) (dg : ∀ i, (D.g i).complexity d)
    (hG : ∀ e ∈ D.X j, D.Good j e)
    (ra : ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ M)
    (rb : ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ M) :
    (D.X j).card ≤ M * ((univ.filter fun a => dirty (D.win j) (D.f a) d).card +
      (univ.filter fun b => dirty (D.win j) (D.g b) d).card + (univ.filter fun a => h < (D.L d j a).card).card) +
      ∑ t∈trials (2*d), (D.kept h j t).card := by
  classical
  let X := D.X j
  let pa := fun a => dirty (D.win j) (D.f a) d
  let pb := fun b => dirty (D.win j) (D.g b) d
  let deep := fun a => h < (D.L d j a).card
  let U := X.filter fun e => pa (D.row e)
  let V := X.filter fun e => pb (D.col e)
  let T := X.filter fun e => deep (D.row e)
  let Y := (trials (2*d)).biUnion (D.kept h j)
  have sub : X ⊆ U ∪ V ∪ T ∪ Y := by
    intro e he
    by_cases ha : pa (D.row e)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,ha⟩)))
    by_cases hb : pb (D.col e)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,hb⟩)))
    by_cases ht : deep (D.row e)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,ht⟩))
    obtain ⟨hz,hn,heq⟩ := hG _ he
    have hc := ((D.f (D.row e)).window (D.g (D.col e)) (df _) (dg _) hn (D.win j).pos (D.win j).le
      (not_not.mp ha) (not_not.mp hb)).1 ⟨D.pos e,hz.1,hz.2,heq⟩
    obtain ⟨t,hm,hit⟩ := hc
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,hm,mem_filter.mpr ⟨he,le_of_not_gt ht,hit⟩⟩)
  have hX : X.card ≤ U.card + V.card + T.card + Y.card := by
    grw [card_le_card sub,card_union_le,card_union_le,card_union_le]
  have hU := removed_le X D.row pa ra
  have hV := removed_le X D.col pb rb
  have hT := removed_le X D.row deep ra
  have hY : Y.card ≤ _ := Finset.card_biUnion_le
  change X.card ≤ M*((univ.filter pa).card+(univ.filter pb).card+(univ.filter deep).card) + _
  rw [mul_comm M]; simp only [Nat.add_mul]
  exact hX.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hU hV) hT) hY)

/-- The global mass estimate for phase-selected shallow marks. No factor equal to the
number of trials is lost in any root charge. -/
theorem budget (J : Finset W) {d s h M : ℕ}
    (df : ∀ i, (D.f i).complexity d) (dg : ∀ i, (D.g i).complexity d)
    (ply : ∀ z, (J.filter fun i => (D.win i).guard (2*d) z).card ≤ s)
    (hG : ∀ j∈J, ∀ e∈D.X j, D.Good j e)
    (ra : ∀ j∈J, ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ M)
    (rb : ∀ j∈J, ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ M) :
    h* (∑ j∈J, (D.X j).card) ≤
      M*(h*((Fintype.card A + Fintype.card B) * (d*s)) + Fintype.card A * Fintype.card B * (4*d*s)) +
        h*(∑ j∈J, ∑ t∈trials (2*d), (D.kept h j t).card) := by
  classical
  let U := ∑ j∈J, (univ.filter fun a => dirty (D.win j) (D.f a) d).card
  let V := ∑ j∈J, (univ.filter fun b => dirty (D.win j) (D.g b) d).card
  let T := ∑ j∈J, (univ.filter fun a => h < (D.L d j a).card).card
  have hU : U ≤ Fintype.card A*(d*s) := dirty_budget J D.win ply univ D.f (fun a _ => df a)
  have hV : V ≤ Fintype.card B*(d*s) := dirty_budget J D.win ply univ D.g (fun b _ => dg b)
  have hT : h*T ≤ Fintype.card A*Fintype.card B*(4*d*s) :=
    (deep_budget J univ (D.L d) h).trans (hint_budget J _ ply _ _ D.f D.g (fun a _ => df a) (fun b _ => dg b))
  have hUV : U+V ≤ (Fintype.card A+Fintype.card B)*(d*s) := by rw [Nat.add_mul]; omega
  have hloc := sum_le_sum (s:=J) (fun j hj => D.local_loss (h:=h) j df dg (hG _ hj) (ra _ hj) (rb _ hj))
  simp only [sum_add_distrib,←mul_sum] at hloc
  change _ ≤ M*(U+V+T)+_ at hloc
  calc
    _ ≤ _ := Nat.mul_le_mul_left h hloc
    _ = M*(h*(U+V)+h*T) + h*(∑ x∈J, ∑ t∈trials (2*d), (D.kept h x t).card) := by ring
    _ ≤ _ := by gcongr

/-- Locate a single trial with more than `target` retained marks, given the natural
pigeonhole budget. Its strict query and geometry both refer to that same window. -/
theorem select (J : Finset W) {d s h M target : ℕ}
    (df : ∀ i, (D.f i).complexity d) (dg : ∀ i, (D.g i).complexity d)
    (ply : ∀ z, (J.filter fun i => (D.win i).guard (2*d) z).card ≤ s)
    (hG : ∀ j∈J, ∀ e∈D.X j, D.Good j e)
    (ra : ∀ j∈J, ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ M)
    (rb : ∀ j∈J, ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ M)
    (enough : M*(h*((Fintype.card A + Fintype.card B)*(d*s)) + Fintype.card A*Fintype.card B*(4*d*s)) +
      h*(J.card*(trials (2*d)).card*target) < h*(∑ j∈J, (D.X j).card)) :
    ∃ j∈J, ∃ t∈trials (2*d), target < (D.kept h j t).card := by
  classical
  by_contra! hall
  have hs : ∑ j∈J, ∑ t∈trials (2*d), (D.kept h j t).card ≤ J.card*((trials (2*d)).card*target) := by
    simpa using sum_le_sum (s:=J) (fun j hj => sum_le_sum (s:=trials (2*d)) (fun t ht => hall j hj t ht))
  rw [←mul_assoc] at hs
  exact not_lt_of_ge ((D.budget J df dg ply hG ra rb).trans (Nat.add_le_add_left (Nat.mul_le_mul_left h hs) _)) enough

omit [DecidableEq W] in
/-- Repetition at a single trial. `X j` may include unsuccessful marks; all returned
tiles are genuine subsets of `X j` and use disjoint row and column supports. -/
theorem repeat_at {d M h m U target J : ℕ} (j : W) (t : Trial (2*d))
    (df : ∀ i, (D.f i).complexity d) (dg : ∀ i, (D.g i).complexity d)
    (ra : ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ M)
    (rb : ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ M)
    (large : target < (D.kept h j t).card)
    {δ p : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hm : 0 < m) (hp : 0 < p) (hp' : p ≤ 1)
    (hn : 1 ≤ Fintype.card B*p) (hsmall : h*p ≤ 1/2)
    (hU : M*max 1 (Cutting.cutoff (δ/160)) ≤ p*(m*U)) (hV : max 1 (Cutting.cutoff (δ/160)) ≤ p*U)
    (room : δ*M*Fintype.card B + (↑(M*(J*U)+M*(J*U)+m*Fintype.card A):ℝ) ≤ target) :
    ∃ T : Finset (Finset E), T.card=J ∧ (∀ S∈T, S ⊆ D.X j ∧ δ*M/20 < p*S.card ∧
      (S.image D.row).card ≤ U ∧ (S.image D.col).card ≤ U) ∧
      ∀ S∈T, ∀ S'∈T, S ≠ S' → Disjoint (S.image D.row) (S'.image D.row) ∧ Disjoint (S.image D.col) (S'.image D.col) := by
  classical
  let X := D.kept h j t
  have sub : X ⊆ D.X j := filter_subset ..
  have cov : ∀ e∈X, (CornerWindow.ranked (D.g' j t)).hit (CornerWindow.query (D.g' j t) (D.q j t (D.row e))) (D.col e) :=
    fun e he => (CornerWindow.ranked_hit ..).mpr ((mem_filter.mp he).2.2)
  have depth (e) (he : e∈X) : ((CornerWindow.ranked (D.g' j t)).conflict univ (CornerWindow.query (D.g' j t) (D.q j t (D.row e)))).card ≤ h := by
    refine (card_le_card ?_).trans (mem_filter.mp he).2.1
    intro b hb
    have H := (CornerWindow.ranked_hit ..).mp (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,candidate (df (D.row e)) (dg b) (D.win j) t H⟩
  obtain ⟨T,hJ,hT,hd⟩ := CornerWindow.repeated X (D.g' j t) (D.q j t) D.row D.col cov hδ hM hm hp hp' hn hsmall
    depth (fun i => (card_le_card (filter_subset_filter _ sub)).trans (ra i))
    (fun i => (card_le_card (filter_subset_filter _ sub)).trans (rb i)) hU hV (room.trans (by exact_mod_cast large.le))
  exact ⟨T,hJ,fun S hS => ⟨((hT _ hS).1).trans sub,(hT _ hS).2⟩,hd⟩

end Deck
/-- To make tiles of quadratic mass `k²`, start from catalogues on the scale `grain L*k`.
All constants below depend only on the common uniformity bound `L`. -/
def grain (L : ℕ) := 128*L^4

def cap (L : ℕ) := L*grain L
def depth (L : ℕ) := 128*(grain L)^2
private def density (L : ℕ) := ((cap L : ℕ):ℝ)⁻¹
private def factor (L : ℕ) := ⌈max 1 (Cutting.cutoff (density L/160))⌉₊

def width (L : ℕ) := 2*depth L*(cap L+1)*factor L

def threshold (L J : ℕ) := 1 + 8*cap L*L^3 + 2*depth L*L^3 + 2*cap L*J*width L

private lemma grain_pos {L : ℕ} (hL : 0 < L) : 0 < grain L := by unfold grain; positivity
private lemma cap_pos {L : ℕ} (hL : 0 < L) : 0 < cap L := Nat.mul_pos hL (grain_pos hL)
private lemma depth_large {L : ℕ} (hL : 0 < L) : 10 ≤ depth L := by
  have h := Nat.pow_pos (grain_pos hL) (n:=2)
  unfold depth; omega

private lemma selection_arith {L J d k n js ts aa bb marks : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hn : threshold L J*k ≤ n) (hw : js*(grain L*k) ≤ L*n) (ht : ts ≤ L) (hd : d ≤ L)
    (ha : aa ≤ n) (hb : bb ≤ n) (hmass : n^2 ≤ L*marks) :
    cap L*k*(depth L*k*((aa+bb)*(d*L)) + aa*bb*(4*d*L)) +
      depth L*k*(js*ts*(4*k*n)) < depth L*k*marks := by
  let h := depth L*k
  let M := cap L*k
  let x := M*(h*((aa+bb)*(d*L)))
  let y := M*(aa*bb*(4*d*L))
  let z := h*(js*ts*(4*k*n))
  have hn0 : 0 < n := (Nat.mul_pos (n:=threshold L J) (by unfold threshold; omega) hk).trans_le hn
  have hh0 : 0 < h := Nat.mul_pos (by have := depth_large hL; omega) hk
  have hn₁ : 8*cap L*L^3*k ≤ n := (Nat.mul_le_mul_right k (by unfold threshold; omega)).trans hn
  have ex : 4*L*x ≤ h*n^2 := calc
    _ ≤ 4*L*(M*(h*((n+n)*(L*L)))) := by dsimp only [x]; gcongr
    _ = h*n*(8*cap L*L^3*k) := by dsimp only [M]; ring
    _ ≤ h*n*n := Nat.mul_le_mul_left _ hn₁
    _ = _ := by ring
  have h₁ : 16*cap L*L^3 ≤ depth L := by unfold depth cap grain; ring_nf; omega
  have ey : 4*L*y ≤ h*n^2 := calc
    _ ≤ 4*L*(M*(n*n*(4*L*L))) := by dsimp only [y]; gcongr
    _ = (16*cap L*L^3)*k*n^2 := by dsimp only [M]; ring
    _ ≤ _ := by dsimp only [h]; gcongr
  have h₂ : 16*L^3 ≤ grain L := by unfold grain; have := Nat.pow_le_pow_right hL (show 3 ≤ 4 by decide); omega
  have ez : 4*L*z ≤ h*n^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=grain L) _ (grain_pos hL)
    calc
      _ = 16*L*h*n*ts*(js*(grain L*k)) := by dsimp only [z]; ring
      _ ≤ 16*L*h*n*L*(L*n) := by gcongr
      _ = (16*L^3)*(h*n^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  change M*(h*((aa+bb)*(d*L)) + aa*bb*(4*d*L)) + z < h*marks
  rw [Nat.mul_add]
  change x+y+z < h*marks
  apply Nat.lt_of_mul_lt_mul_left (a:=4*L)
  have h': 0 < h*n^2 := Nat.mul_pos hh0 (Nat.pow_pos hn0)
  calc
    4*L*(x+y+z) = 4*L*x + 4*L*y + 4*L*z := by ring
    _ ≤ h*n^2 + h*n^2 + h*n^2 := by gcongr
    _ < 4*h*n^2 := by rw [Nat.mul_assoc 4 h (n^2)]; omega
    _ ≤ 4*h*(L*marks) := Nat.mul_le_mul_left _ hmass
    _ = _ := by ring

private lemma live_cols {L J k n js bb marks : ℕ} (hL : 0 < L) (hk : 0 < k) (hn : threshold L J*k ≤ n)
    (hw : js*(grain L*k) ≤ L*n) (hmass : n^2 ≤ L*marks) (hcap : marks ≤ js*(cap L*k*bb)) :
    2*(depth L*k) ≤ bb := by
  have hn0 : 0 < n := (Nat.mul_pos (n:=threshold L J) (by unfold threshold; omega) hk).trans_le hn
  have hbound : n ≤ L^3*bb := Nat.le_of_mul_le_mul_right (c:=n) (calc
    n*n = n^2 := by ring
    _ ≤ L*(js*(cap L*k*bb)) := hmass.trans (Nat.mul_le_mul_left L hcap)
    _ = L*L*(js*(grain L*k))*bb := by unfold cap; ring
    _ ≤ L*L*(L*n)*bb := by gcongr
    _ = _ := by ring) hn0
  apply Nat.le_of_mul_le_mul_left (c:=L^3) _ (Nat.pow_pos hL)
  calc
    _ = 2*depth L*L^3*k := by ring
    _ ≤ n := (Nat.mul_le_mul_right k (by unfold threshold; omega)).trans hn
    _ ≤ _ := hbound

namespace Deck
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq W]
variable (D : Deck A B E W)

/-- A dense bounded-ply window cover of rational coincidences contains a single window
with arbitrarily many disjoint tiles. Every tile has at least `k²` original marks, with
at most `width L * k` active labels in each moving role. `L` does not vary with `k`, `n`,
or the desired number of repeats `J`. There are no restrictions on conditioning or speed. -/
theorem packing (S : Finset W) {L J d k n : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hn : threshold L J*k ≤ n) (hw : S.card*(grain L*k) ≤ L*n) (ht : (trials (2*d)).card ≤ L) (hd : d ≤ L)
    (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n) (hmass : n^2 ≤ L*∑ j∈S, (D.X j).card)
    (df : ∀ i, (D.f i).complexity d) (dg : ∀ i, (D.g i).complexity d)
    (ply : ∀ z, (S.filter fun i => (D.win i).guard (2*d) z).card ≤ L)
    (hG : ∀ j∈S, ∀ e∈D.X j, D.Good j e)
    (ra : ∀ j∈S, ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ cap L*k)
    (rb : ∀ j∈S, ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ cap L*k) :
    ∃ j∈S, ∃ T : Finset (Finset E), T.card=J ∧ (∀ V∈T, V ⊆ D.X j ∧ k^2 ≤ V.card ∧
        (V.image D.row).card ≤ width L*k ∧ (V.image D.col).card ≤ width L*k) ∧
      (∀ V∈T, ∀ V'∈T, V ≠ V' → Disjoint (V.image D.row) (V'.image D.row) ∧ Disjoint (V.image D.col) (V'.image D.col)) := by
  classical
  let h := depth L*k
  let M := cap L*k
  let U := width L*k
  have hnpos := cap_pos hL
  have hdp := depth_large hL
  have hM : 0 < M := Nat.mul_pos hnpos hk
  have hz : 0 < h := Nat.mul_pos (by omega : 0 < depth L) hk
  have room' : 2*cap L*J*width L*k ≤ n := (Nat.mul_le_mul_right k (by unfold threshold; omega)).trans hn
  have hot := D.select S df dg ply hG ra rb (selection_arith hL hk hn hw ht hd ha hb hmass)
  obtain ⟨j,hj,t,_,large⟩ := hot
  have hc : (∑ j∈S, (D.X j).card) ≤ S.card*(M*Fintype.card B) := by
    simpa using sum_le_sum (s:=S) (fun j hj => card_le_mul_card_image_of_maps_to
      (f:=D.col) (t:=univ) (fun _ _ => mem_univ _) M (fun i _ => rb _ hj i))
  have hnB : 2*h ≤ Fintype.card B := live_cols hL hk hn hw hmass hc
  let p := (2*(h:ℝ))⁻¹
  have invpos : 0 < 2*(h:ℝ) := by positivity
  have hp : 0 < p := inv_pos.mpr invpos
  have hp' : p ≤ 1 := (inv_le_one₀ invpos).mpr (by exact_mod_cast (by omega : 1 ≤ 2*h))
  have hB : 1 ≤ Fintype.card B*p := by
    simpa only [p,←div_eq_mul_inv,one_le_div invpos] using (show 2*(h:ℝ) ≤ Fintype.card B by exact_mod_cast hnB)
  have hsmall : (h:ℝ)*p ≤ 1/2 := by dsimp only [p]; rw [←div_eq_mul_inv,div_le_div_iff₀ invpos (by norm_num)]; linarith
  have hδ : 0 < density L := inv_pos.mpr (by exact_mod_cast hnpos)
  have hcut : max 1 (Cutting.cutoff (density L/160)) ≤ (factor L:ℝ) := Nat.le_ceil _
  have hcap : (density L)*(M:ℝ) = k := by
    simp only [density,M,Nat.cast_mul,←mul_assoc,inv_mul_cancel₀ (show (cap L:ℝ) ≠ 0 by exact_mod_cast hnpos.ne'),one_mul]
  have hU : (M:ℝ)*max 1 (Cutting.cutoff (density L/160)) ≤ p*((k:ℝ)*(U:ℝ)) := by
    apply (le_inv_mul_iff₀ invpos).mpr
    refine le_trans (b:=2*(h:ℝ)*((M:ℝ)*(factor L:ℝ))) ?_ ?_
    · gcongr
    · exact_mod_cast (calc
        2*h*(M*factor L) = k*((2*depth L*cap L*factor L)*k) := by dsimp only [h,M]; ring
        _ ≤ k*U := by dsimp only [U,width]; gcongr; omega)
  have hV : max 1 (Cutting.cutoff (density L/160)) ≤ p*(U:ℝ) := by
    apply (le_inv_mul_iff₀ invpos).mpr
    refine le_trans (b:=2*(h:ℝ)*(factor L:ℝ)) ?_ ?_
    · gcongr
    · exact_mod_cast (calc
        2*h*factor L = (2*depth L*1*factor L)*k := by dsimp only [h]; ring
        _ ≤ U := by dsimp only [U,width]; gcongr; omega)
  have room : density L*(M:ℝ)*Fintype.card B + (↑(M*(J*U)+M*(J*U)+k*Fintype.card A):ℝ) ≤ (↑(4*k*n):ℝ) := by
    rw [hcap]
    exact_mod_cast (calc
      k*Fintype.card B + (M*(J*U)+M*(J*U)+k*Fintype.card A) ≤ k*n + (M*(J*U)+M*(J*U)+k*n) := by gcongr
      _ = k*n + k*(2*cap L*J*width L*k) + k*n := by dsimp only [M,U]; ring
      _ ≤ k*n + k*n + k*n := by gcongr
      _ ≤ 4*k*n := by rw [mul_assoc]; omega)
  obtain ⟨T,htj,good,dis⟩ := D.repeat_at j t df dg (ra _ hj) (rb _ hj) large hδ hM hk hp hp' hB hsmall hU hV room
  refine ⟨j,hj,T,htj,?_,dis⟩
  intro V hV
  obtain ⟨sub,hsz,h1,h2⟩ := good V hV
  refine ⟨sub,?_,h1,h2⟩
  rw [hcap] at hsz
  change (k:ℝ)/20 < (2*(h:ℝ))⁻¹ * V.card at hsz
  have he := (lt_inv_mul_iff₀ invpos).mp hsz
  have H : (k:ℝ)^2 ≤ 2*(h:ℝ)*((k:ℝ)/20) := by
    have hh : (10:ℝ)*(k:ℝ) ≤ h := by exact_mod_cast Nat.mul_le_mul_right k hdp
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ) by positivity)]
  exact_mod_cast H.trans he.le

end Deck
end
end Erdos104.AnnularTiles
