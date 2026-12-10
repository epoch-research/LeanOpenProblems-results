import Submission.Proof66.Work66.Digit
/-! Transport of a good pair of slot words using only a bounded local table. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
noncomputable section
namespace E66.Slot
variable (l : Slot)
/-- The factor of `regularPair` associated to the two slot words. -/
def pairReg (u v a b : ℕ) := l.regular u v ((l.x a + l.x b)%l.p) ((l.y a + l.y b)%l.p)
def TableEq (u v z z' : ℕ) : Prop := ∀ e ≤ 1, ∀ f ≤ 1,
  l.recordSet u v e f z = l.recordSet u v e f z' ∧
  (l.regular u v (shift l.p e (l.x z)) (shift l.p f (l.y z)) ↔
   l.regular u v (shift l.p e (l.x z')) (shift l.p f (l.y z')))
private theorem eq_bit {d a b e c q : ℕ} (ha:a<d) (hb:b<d) (he:e≤1) (h:a+b+e=c+d*q) : q ≤ 1 := by
  by_contra! hq
  have : d*2 ≤ d*q := Nat.mul_le_mul_left _ hq
  omega

private theorem div_of_balance {d a b : ℕ} (h : a < d) (q : ℕ) (he : b=a+d*q) : b/d=q := by
  rw [he, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,zero_add]

private theorem mod_of_balance {d a b : ℕ} (h : a < d) (q : ℕ) (he : b=a+d*q) : b%d=a := by
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

/-- Any representation at `z` can be transferred to target `z'` with exactly the same
endpoint observations, provided they agree on the local solution table and guard digits. -/
theorem transport {u v z z' a b e f : ℕ} (ha : a < l.size) (hb : b < l.size)
    (hz : z < l.size) (hz' : z' < l.size) (he : e ≤ 1) (hsum : a+b+e=z+l.size*f)
    (htab : l.TableEq u v z z') (hg : l.gx z = l.gx z') (hh : l.gy z = l.gy z')
    (hma : l.mask u a) (hmb : l.mask v b) (hreg : l.pairReg u v a b) :
    ∃ a' b', a'<l.size ∧ b'<l.size ∧ a'+b'+e=z'+l.size*f ∧
      l.mask u a' ∧ l.mask v b' ∧ l.obs u a' = l.obs u a ∧ l.obs v b'=l.obs v b ∧
      l.pairReg u v a' b' := by
  obtain ⟨dx, ey, dy, hx, hG, hy, hH⟩ := l.slot_digits_balance ha hb hz hsum
  have hp := Nat.zero_lt_one.trans l.hp; have hS := Nat.zero_lt_one.trans l.hS
  have Bx (t : ℕ) : l.x t < l.p := Nat.mod_lt _ hp
  have By (t : ℕ) : l.y t < l.p := Nat.mod_lt _ hp
  have BG (t : ℕ) : l.gx t < l.S := Nat.mod_lt _ hS
  have BH (t : ℕ) : l.gy t < l.S := Nat.mod_lt _ hS
  have hdx := eq_bit (Bx a) (Bx b) he hx
  have hey := eq_bit (BG a) (BG b) hdx hG
  have sx := (RadixSum.mod_eq_shift (he.trans l.hp.le) (Bx z)).1 (mod_of_balance (Bx z) dx hx)
  have sy := (RadixSum.mod_eq_shift (hey.trans l.hp.le) (By z)).1 (mod_of_balance (By z) dy hy)
  change l.y a=l.val u (l.x a) at hma
  change l.y b=l.val v (l.x b) at hmb
  have hin : (l.x a,l.x b) ∈ l.roots u v (shift l.p e (l.x z)) (shift l.p ey (l.y z)) := by
    rw [mem_roots]; exact ⟨Bx _,Bx _,sx,by simpa only [←hma,←hmb] using sy⟩
  have ht := htab e he ey hey
  have hrec : l.recOf u v e ey (l.x a,l.x b) ∈ l.recordSet u v e ey z' := by
    rw [←ht.1]; exact mem_image_of_mem _ hin
  obtain ⟨⟨A,B⟩,hAB,hr⟩ := mem_image.mp hrec
  rw [mem_roots] at hAB
  obtain ⟨hA,hB,sx',sy'⟩ := hAB
  simp only [recOf,Prod.mk.injEq] at hr
  rcases hr with ⟨ca,cb,rx,ry⟩
  rw [div_of_balance (Bx z) dx hx] at rx
  rw [←hma,←hmb,div_of_balance (By z) dy hy] at ry
  let a' := l.word A (l.gx a) (l.val u A) (l.gy a)
  let b' := l.word B (l.gx b) (l.val v B) (l.gy b)
  have hvA := l.hval u A; have hvB := l.hval v B
  have ha' : a'<l.size := l.word_lt hA (BG a) hvA (BH a)
  have hb' : b'<l.size := l.word_lt hB (BG b) hvB (BH b)
  have hx' : A+B+e=l.x z'+l.p*dx := by
    have m₁ := (RadixSum.mod_eq_shift (he.trans l.hp.le) (Bx z')).2 sx'
    exact ((Nat.mod_add_div (A+B+e) l.p).symm).trans (by rw [m₁,rx])
  have hy' : l.val u A+l.val v B+ey=l.y z'+l.p*dy := by
    have m₂ := (RadixSum.mod_eq_shift (hey.trans l.hp.le) (By z')).2 sy'
    exact ((Nat.mod_add_div (l.val u A+l.val v B+ey) l.p).symm).trans (by rw [m₂,ry])
  have hs := l.word_balance hx' (hG.trans (congrArg (·+l.S*ey) hg)) hy' (hH.trans (congrArg (·+l.S*f) hh))
  rw [l.word_of_lt hz'] at hs
  refine ⟨a', b', ha', hb', hs, ?_,?_,?_,?_,?_⟩
  · simp [mask,a',hA,hvA,BG a]
  · simp [mask,b',hB,hvB,BG b]
  · simp [obs,a',hA,BG a,hvA,BH a,ca]
  · simp [obs,b',hB,BG b,hvB,BH b,cb]
  · change l.regular u v _ _ at hreg
    rw [sx,sy] at hreg
    simpa only [pairReg,a',b',x_word _ _ _ _ hA,x_word _ _ _ _ hB,
      y_word _ _ hA (BG a) hvA,y_word _ _ hB (BG b) hvB,sx',sy'] using ht.2.1 hreg
end E66.Slot
