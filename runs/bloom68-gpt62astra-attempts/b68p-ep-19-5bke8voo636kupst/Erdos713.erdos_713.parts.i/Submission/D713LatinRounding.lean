import Submission.D713LatinQuotient

/-! The finite rounding estimate. Each good row comes with a *bijection* of
row names predicting its left products; the cost is mean Hamming distance,
not a pointwise or all-pairs hypothesis. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
noncomputable section
open Finset
open scoped Classical
variable {X : Type*} [Fintype X] [Nonempty X]

abbrev Move (X : Type*) := Equiv.Perm X × Equiv.Perm X

/-- `u.1` acts on permutations, `u.2` on row names. -/
def loss (f : X → Equiv.Perm X) (u : Move X) (i : X) := hd (u.1 * f i) (f (u.2 i))
def cost (f : X → Equiv.Perm X) (u : Move X) := avg (loss f u)
omit [Nonempty X] in
@[simp] theorem loss_nn (f : X → Equiv.Perm X) (u : Move X) (i : X) : 0 ≤ loss f u i := hd_nn ..
@[simp] theorem cost_one (f : X → Equiv.Perm X) : cost f 1 = 0 := by change avg (fun i ↦ hd (1*f i) (f i)) = 0; simp
omit [Nonempty X] in
theorem cost_mul (f : X → Equiv.Perm X) (u v : Move X) : cost f (u*v) ≤ cost f u + cost f v := by
  have h (i : X) : loss f (u*v) i ≤ loss f u (v.2 i) + loss f v i := by
    simpa [loss, mul_assoc, Equiv.Perm.mul_apply, add_comm] using
      hd_tri (u.1*(v.1*f i)) (u.1*f (v.2 i)) (f (u.2 (v.2 i)))
  simpa [cost] using avg_mono h
omit [Nonempty X] in
@[simp] theorem cost_inv (f : X → Equiv.Perm X) (u : Move X) : cost f u⁻¹ = cost f u := by
  unfold cost; rw [← avg_perm u.2 (loss f u⁻¹)]
  congr 1; funext i; unfold loss; simp only [Prod.fst_inv,Prod.snd_inv]
  rw [← hd_left u.1]; simp [hd_symm]

/-- Input to the permutation-difference construction. The set of good names
need not be closed and need not contain an identity. -/
structure RowModel (f : X → Equiv.Perm X) (e : ℝ) where
  good : X → Prop
  shift : X → Equiv.Perm X
  outside : avg (fun i ↦ bit (¬good i)) ≤ e
  separated : ∀ i j, good i → good j → i ≠ j → 3/4 ≤ hd (f i) (f j)
  invol : ∀ i, good i → hd (f i)⁻¹ (f i) ≤ 1/4
  accurate : ∀ i, good i → cost f (f i,shift i) ≤ e

private theorem count_complement {Y : Type*} [Fintype Y] [Nonempty Y] (p : Y → Prop) :
      ((univ.filter p).card:ℝ) + Fintype.card Y * avg (fun x ↦ bit (¬p x)) = Fintype.card Y := by
    rw [← card_avg_bit, ← mul_add, ← avg_add]
    have H (i : Y) : bit (p i) + bit (¬p i) = 1 := by by_cases hi : p i <;> simp [hi]
    simp only [H,avg_const,mul_one]

namespace RowModel
variable {f : X → Equiv.Perm X} {e : ℝ} (M : RowModel f e)

include M in
omit [Nonempty X] in
theorem nonneg : 0 ≤ e := (avg_nn fun _ ↦ bit_nn _).trans M.outside

abbrev Name := Option {i // M.good i}
abbrev Word := M.Name × M.Name

def gen : M.Name → Move X
  | none => 1
  | some i => (f i, M.shift i)

def word (w : M.Word) : Move X := M.gen w.1 * (M.gen w.2)⁻¹

theorem gen_cost (a : M.Name) : cost f (M.gen a) ≤ e := by
  cases a with
  | none => simpa [gen] using M.nonneg
  | some i => exact M.accurate i i.2

theorem word_cost (w : M.Word) : cost f (M.word w) ≤ 2*e := by
  have h := cost_mul f (M.gen w.1) (M.gen w.2)⁻¹; rw [cost_inv] at h
  unfold word; linarith only [h,M.gen_cost w.1,M.gen_cost w.2]

/-- Test two differences at one common input where both predictions are good. -/
theorem gap (he : e < 1/256) (a b : M.Word) (h : hd (M.word a).1 (M.word b).1 < 1/2) :
    hd (M.word a).1 (M.word b).1 ≤ 6*e := by
  let u := M.word a; let v := M.word b
  let B (i : X) := bit (¬ M.good i)
  have tr (p : Equiv.Perm X) : avg (fun i ↦ B (p i)) ≤ e := (avg_perm p B).le.trans M.outside
  obtain ⟨i,hi⟩ := exists_le_avg fun i ↦ loss f u i + loss f v i + B (u.2 i) + B (v.2 i)
  simp only [avg_add] at hi
  have hu : avg (loss f u) ≤ 2*e := M.word_cost a
  have hv : avg (loss f v) ≤ 2*e := M.word_cost b
  have hi' : loss f u i + loss f v i + B (u.2 i) + B (v.2 i) ≤ 6*e := by linarith [tr u.2,tr v.2]
  have nn (j : X) : 0 ≤ B j := bit_nn _
  have gu : M.good (u.2 i) := not_not.mp (bit_lt_one (show B _ < 1 by linarith [nn (v.2 i),loss_nn f u i, loss_nn f v i]))
  have gv : M.good (v.2 i) := not_not.mp (bit_lt_one (show B _ < 1 by linarith [nn (u.2 i),loss_nn f u i, loss_nn f v i]))
  have near : hd (u.1*f i) (f (u.2 i)) + hd (v.1*f i) (f (v.2 i)) ≤ 6*e := by
    change loss f u i + loss f v i ≤ _; linarith [nn (u.2 i),nn (v.2 i)]
  change hd u.1 v.1 < 1/2 at h
  change hd u.1 v.1 ≤ _
  by_cases eq : u.2 i = v.2 i
  · rw [eq] at near
    linarith only [near,hd_tri (u.1*f i) (f (v.2 i)) (v.1*f i),hd_right u.1 v.1 (f i),hd_symm (v.1*f i) (f (v.2 i))]
  · have sep := M.separated _ _ gu gv eq
    linarith only [he,h,sep,near,hd_right u.1 v.1 (f i),hd_symm (u.1*f i) (f (u.2 i)),
      hd_tri (f (u.2 i)) (u.1*f i) (v.1*f i), hd_tri (f (u.2 i)) (v.1*f i) (f (v.2 i))]

/-- Pick a good input with a good rounded output for the four-letter word. -/
theorem round_prod (he : e < 1/256) (a b : M.Word) : ∃ c : M.Word,
    hd (M.word c).1 ((M.word a).1 * (M.word b).1) ≤ 6*e := by
  let u := M.word a * M.word b
  let B (i : X) := bit (¬ M.good i)
  have hc : avg (loss f u) ≤ 4*e := by
    change cost f (M.word a * M.word b) ≤ _
    linarith only [cost_mul f (M.word a) (M.word b),M.word_cost a,M.word_cost b]
  obtain ⟨i,hi⟩ := exists_le_avg fun i ↦ loss f u i + B i + B (u.2 i)
  simp only [avg_add,avg_perm] at hi
  have hB : avg B ≤ e := M.outside
  have nn (j : X) : 0 ≤ B j := bit_nn _
  have gi : M.good i := not_not.mp (bit_lt_one (show B i < 1 by linarith [loss_nn f u i,nn (u.2 i)]))
  have gj : M.good (u.2 i) := not_not.mp (bit_lt_one (show B _ < 1 by linarith [loss_nn f u i,nn i]))
  refine ⟨(some ⟨_,gj⟩,some ⟨i,gi⟩),?_⟩
  change hd (f (u.2 i)*(f i)⁻¹) u.1 ≤ _
  rw [← hd_right _ _ (f i), inv_mul_cancel_right, hd_symm]
  change loss f u i ≤ _; linarith [nn i,nn (u.2 i)]

def chunk (he : e < 1/256) : Chunk X M.Word (6*e) where
  val w := (M.word w).1
  unit := (none,none)
  unit_val := by simp [word,gen]
  flip w := w.swap
  flip_val w := by simp [word]
  prod a b := (M.round_prod he a b).choose
  close_prod a b := (M.round_prod he a b).choose_spec
  gap := M.gap he
  small := by linarith

/-- Counting one representative per class. For a fixed input, all representatives
with loss `< 1/4` have different predicted outputs. -/
theorem order_upper (he : e < 1/256) :
    (Fintype.card (M.chunk he).Q : ℝ) * (1-8*e) ≤ Fintype.card X := by
  let R := M.chunk he
  let m (q : R.Q) := M.word (R.rep q)
  let ok (q : R.Q) (i : X) := loss f (m q) i < 1/4
  have row (q : R.Q) : 1 - 8*e ≤ avg (fun i ↦ bit (ok q i)) := by
    have hp (i : X) : 1 ≤ bit (ok q i) + 4*loss f (m q) i := by
      by_cases ho : ok q i
      · simp [ho,loss_nn]
      · have : 1/4 ≤ loss f (m q) i := le_of_not_gt ho
        simp only [bit_neg ho,zero_add]; linarith
    have hh := avg_mono hp
    simp only [avg_const,avg_add,avg_mul] at hh
    have H : avg (loss f (m q)) ≤ 2*e := M.word_cost _
    linarith
  have col (i : X) : (Fintype.card R.Q : ℝ) * avg (fun q ↦ bit (ok q i)) ≤ Fintype.card X := by
    rw [card_avg_bit]; exact_mod_cast card_le_card_of_injOn (fun q ↦ (m q).2 i)
      (t := (univ : Finset X)) (by simp [Set.MapsTo]) (by
        intro q hq r hr heq
        have hq' := (mem_filter.mp hq).2
        have hr' := (mem_filter.mp hr).2
        apply R.eq_of_close
        change hd (m q).1 (m r).1 < 1/2
        change hd ((m q).1*f i) (f ((m q).2 i)) < 1/4 at hq'
        change hd ((m r).1*f i) (f ((m r).2 i)) < 1/4 at hr'
        dsimp only at heq; rw [heq] at hq'
        linarith only [hq',hr',hd_right (m q).1 (m r).1 (f i),hd_tri ((m q).1*f i) (f ((m r).2 i)) ((m r).1*f i),
          hd_symm ((m r).1*f i) (f ((m r).2 i))])
  have hc := avg_mono col; simp only [avg_mul,avg_const] at hc
  have hr := avg_mono row; rw [avg_const,avg_swap] at hr
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hc

include M in
/-- Finite form of the last step: the relative deficit on each side is linear
in the model error `e`. -/
theorem binary (he : e < 1/256) : ∃ j : ℕ,
    (1-e) * Fintype.card X ≤ (2:ℝ)^j ∧ (2:ℝ)^j * (1-8*e) ≤ Fintype.card X := by
  classical
  let R := M.chunk he
  let S := univ.filter M.good
  let I := univ.filter fun q : R.Q ↦ q⁻¹ = q
  let name (i : X) (hi : M.good i) : M.Word := (some ⟨i,hi⟩,none)
  have hn (i : X) (hi : M.good i) : R.val (name i hi) = f i := by simp [R,chunk,name,word,gen]
  have emb : S.card ≤ I.card := card_le_card_of_injective (f := fun i : S ↦
      (⟨R.cls (name i (mem_filter.mp i.2).2),mem_filter.mpr ⟨mem_univ _,R.cls_inv_eq (by rw [hn]; exact M.invol _ (mem_filter.mp i.2).2)⟩⟩ : I)) (by
    intro i j hij; apply Subtype.ext; by_contra h
    have h' := R.cls_eq.mp (congrArg Subtype.val hij)
    simp only [hn] at h'
    linarith only [h',M.separated i j (mem_filter.mp i.2).2 (mem_filter.mp j.2).2 h])
  let n : ℝ := Fintype.card X; let g : ℝ := Fintype.card R.Q
  have hnpos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hgpos : 0 < g := Nat.cast_pos.mpr Fintype.card_pos
  have low : (1-e)*n ≤ I.card := by
    have out := mul_le_mul_of_nonneg_left M.outside hnpos.le
    have H : (S.card:ℝ) ≤ I.card := by exact_mod_cast emb
    have hh : (S.card:ℝ) + n * avg (fun i ↦ bit (¬M.good i)) = n := count_complement M.good
    linarith only [out,H,hh]
  have upper : g * (1-8*e) ≤ n := M.order_upper he
  have split : (I.card:ℝ) + g * avg (fun q : R.Q ↦ bit (q⁻¹ ≠ q)) = g := count_complement (fun q : R.Q ↦ q⁻¹ = q)
  have hh : avg (fun q : R.Q ↦ bit (q⁻¹ ≠ q)) < 1/4 := by
    apply lt_of_mul_lt_mul_left (a := g) _ hgpos.le
    have h1 : 15/16 * n ≤ (1-e)*n := by nlinarith only [mul_nonneg (show 0 ≤ 1/16-e by linarith) hnpos.le]
    have h2 : 15/16 * g ≤ n := by nlinarith only [upper,mul_nonneg (show 0 ≤ 1/16-8*e by linarith) hgpos.le]
    linarith only [split,h1,h2,low,hgpos]
  obtain ⟨j,hj⟩ := power_two_of_three_quarters hh
  have hg : g = (2:ℝ)^j := by dsimp [g]; exact_mod_cast hj
  have hs : (I.card:ℝ) ≤ g := by dsimp [g]; exact_mod_cast card_le_univ I
  exact ⟨j,hg ▸ (low.trans hs),hg ▸ upper⟩

end RowModel
end
end D713.Latin
