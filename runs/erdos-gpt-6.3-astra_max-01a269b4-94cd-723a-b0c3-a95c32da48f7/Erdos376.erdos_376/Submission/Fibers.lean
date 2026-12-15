import Submission.Completion
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi

/-! # Common translated witnesses in long blocks -/

namespace Erdos376

private theorem codes (p q : ℕ) (hp : 1 < p) (hq : 2*q = p+1) (a : ℕ) :
    ∃ f : (Fin a → Fin q) → ℕ, Function.Injective f ∧ ∀ x, f x < p^a ∧ Low p (f x) := by
  induction a with
  | zero =>
    refine ⟨fun _ => 0, fun x y _ => Subsingleton.elim _ _, fun _ => ?_⟩
    exact ⟨by simp,low_single (d := 0) (by omega)⟩
  | succ a ih =>
    obtain ⟨f,hf,hx⟩ := ih
    let g (x : Fin (a+1) → Fin q) := (x 0).val + p * f (Fin.tail x)
    have lh (x : Fin (a+1) → Fin q) : 2*(x 0).val < p := by have := (x 0).isLt; omega
    have lim (x : Fin (a+1) → Fin q) : (x 0).val < p := by have := lh x; omega
    refine ⟨g, ?_, ?_⟩
    · intro x y h
      have h₀ := congrArg (· % p) h
      have h₁ := congrArg (· / p) h
      simp only [g, Nat.add_mul_div_left _ _ (show 0 < p by omega), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lim x), Nat.mod_eq_of_lt (lim y),
        Nat.div_eq_of_lt (lim x), Nat.div_eq_of_lt (lim y), zero_add] at h₀ h₁
      have e : x 0 = y 0 := Fin.ext h₀
      have e' : Fin.tail x = Fin.tail y := hf h₁
      funext i
      cases i using Fin.cases with
      | zero => exact e
      | succ j => exact congrFun e' j
    · intro x
      obtain ⟨ht,hl⟩ := hx (Fin.tail x)
      constructor
      · unfold g
        rw [pow_succ']
        nlinarith [lim x,Nat.mul_le_mul_left p (Nat.succ_le_of_lt ht)]
      · have hh := low_append (a := 1) (by omega) hl (low_single (lh x)) (by simpa using lim x)
        simpa only [pow_one] using hh

/-- A code with `k` prescribed zero digits at the least significant end. -/
private theorem guard_codes (p q : ℕ) (hp : 1 < p) (hq : 2*q = p+1) (a k : ℕ) :
    ∃ f : (Fin a → Fin q) → ℕ, Function.Injective f ∧ ∀ x,
      f x < p^(k+a) ∧ Low p (f x) ∧ p^k ∣ f x := by
  obtain ⟨f,hf,h⟩ := codes p q hp hq a
  have pp : 0 < p^k := pow_pos (by omega) _
  refine ⟨fun x => p^k * f x, ?_, fun x => ?_⟩
  · intro x y he
    exact hf (Nat.eq_of_mul_eq_mul_left pp he)
  · rw [pow_add]
    refine ⟨Nat.mul_lt_mul_of_pos_left (h x).1 pp, ?_, dvd_mul_right _ _⟩
    simpa using (low_append (by omega) (h x).2 (low_single (by omega)) pp)

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

private theorem power_margin (n k : ℕ) (hk : k < n) :
    (2*2^(1000*n+3*k))^2 * 2^(16*n) <
      2^(630*n) * (3^(430*n) * 4^(356*n)) := by
  have h : 2^(680*n) ≤ 3^(430*n) := by
    rw [pow_mul, pow_mul 3]
    exact Nat.pow_le_pow_left (by decide) n
  have h' : 2^(712*n) = 4^(356*n) := by
    rw [← show 2^2 = 4 by decide, ← pow_mul]
    congr 1
    ring
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (2^(630*n)) (Nat.mul_le_mul h h'.le))
  rw [← pow_add, ← pow_add, show 2*2^(1000*n+3*k) = 2^(1000*n+3*k+1) by rw [pow_succ'],
    ← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A legal word, with no nonzero digits outside `[k,b)`. -/
def Block (p k b x : ℕ) : Prop := p^k ∣ x ∧ x < p^b ∧ Low p x

private theorem codes_bounded {p q a : ℕ} (hp : 1 < p) (hq : 2*q = p+1)
    (h : p^a ≤ 2^1000) (hp8 : p ≤ 2^3) (n k : ℕ) (hk : k < n) :
    ∃ f : (Fin (a*n) → Fin q) → ℕ, Function.Injective f ∧ ∀ x,
      f x < 2^(1000*n+3*k) ∧ Block p k (1003*n) (f x) := by
  obtain ⟨f,hf,hx⟩ := guard_codes p q hp hq (a*n) k
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hx x
  have hb : f x < 2^(1000*n+3*k) := by
    apply h₁.trans_le
    rw [add_comm k, pow_add, pow_add, pow_mul p, pow_mul 2, pow_mul 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h n) (Nat.pow_le_pow_left hp8 k)
  have hb' : 2^(1000*n+3*k) ≤ p^(1003*n) :=
    (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨hb,h₃,hb.trans_le hb',h₂⟩

/-- A simultaneous recurrence with translations. Given a starting position `k`,
find three fixed legal blocks and many distinct common increments, each of which
can be added to these blocks while keeping every digit legal. -/
theorem translated_blocks (k n : ℕ) (hk : k < n) :
    ∃ x y z : ℕ, ∃ S : Finset ℕ, 0 ∈ S ∧ 2^(16*n) < S.card ∧
    ∀ d ∈ S, d < 2^(1003*n) ∧ Block 3 k (1003*n) (x+d) ∧
      Block 5 k (1003*n) (y+d) ∧ Block 7 k (1003*n) (z+d) := by
  obtain ⟨f,hf,cf⟩ := codes_bounded (p:=3) (q:=2) (a:=630) (by decide) (by decide)
    (by decide) (by decide) n k hk
  obtain ⟨g,hg,cg⟩ := codes_bounded (p:=5) (q:=3) (a:=430) (by decide) (by decide)
    (by decide) (by decide) n k hk
  obtain ⟨h,hh,ch⟩ := codes_bounded (p:=7) (q:=4) (a:=356) (by decide) (by decide)
    (by decide) (by decide) n k hk
  let W := (Fin (630*n) → Fin 2) × (Fin (430*n) → Fin 3) × (Fin (356*n) → Fin 4)
  let M := 2^(1000*n+3*k)
  let row (w : W) : Fin (2*M) × Fin (2*M) :=
    (⟨f w.1 + (M-g w.2.1), by have : f w.1 < M := (cf _).1; omega⟩,
     ⟨f w.1 + (M-h w.2.2), by have : f w.1 < M := (cf _).1; omega⟩)
  have hc : Fintype.card (Fin (2*M) × Fin (2*M)) * 2^(16*n) < Fintype.card W := by
    simpa only [W,M,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,pow_two]
      using power_margin n k hk
  obtain ⟨r,hr⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card row hc
  let T := Finset.univ.filter fun w => row w = r
  have ht : 2^(16*n) < T.card := hr
  obtain ⟨w₀,hw₀,hmin⟩ := Finset.exists_min_image T (fun w => f w.1)
    (Finset.card_pos.mp ((Nat.zero_le _).trans_lt ht))
  let diff (w : W) := f w.1 - f w₀.1
  have eqs (w : W) (hw : w ∈ T) : f w₀.1 + diff w = f w.1 ∧
      g w₀.2.1 + diff w = g w.2.1 ∧ h w₀.2.2 + diff w = h w.2.2 := by
    have eq := (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₀).2.symm
    have e1 := congrArg (fun z => z.1.val) eq
    have e2 := congrArg (fun z => z.2.val) eq
    change f w.1 + (M-g w.2.1) = f w₀.1 + (M-g w₀.2.1) at e1
    change f w.1 + (M-h w.2.2) = f w₀.1 + (M-h w₀.2.2) at e2
    have l1 : g w.2.1 < M := (cg _).1
    have l2 : h w.2.2 < M := (ch _).1
    have l3 : g w₀.2.1 < M := (cg _).1
    have l4 : h w₀.2.2 < M := (ch _).1
    have le : f w₀.1 ≤ f w.1 := hmin w hw
    unfold diff
    omega
  refine ⟨f w₀.1,g w₀.2.1,h w₀.2.2,T.image diff,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨w₀,hw₀,Nat.sub_self _⟩
  · rw [Finset.card_image_of_injOn]
    · exact ht
    · intro w₁ h₁ w₂ h₂ e
      obtain ⟨a,b,c⟩ := eqs w₁ h₁
      obtain ⟨a',b',c'⟩ := eqs w₂ h₂
      rw [e] at a b c
      exact Prod.ext (hf (a.symm.trans a'))
        (Prod.ext (hg (b.symm.trans b')) (hh (c.symm.trans c')))
  · intro d hd
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a,b,c⟩ := eqs w hw
    rw [a,b,c]
    have hm : 2^(1000*n+3*k) ≤ 2^(1003*n) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨(Nat.sub_le _ _).trans_lt ((cf w.1).1.trans_le hm),
      (cf _).2,(cg _).2,(ch _).2⟩

end Erdos376
