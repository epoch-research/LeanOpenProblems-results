import Submission.Proof66.Work66.SlotBlock

/-! Exact prefix recursion in the contiguous mixed-radix layout. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Radix
open Finset Erdos66.SlotGuard
open scoped Classical

lemma succSize (L : Layout) (n : ℕ) : L.M (n+1) = L.M n * (L.slot n).size := by simp [Layout.M,prod_range_succ]
lemma dividesSize (L : Layout) {i j : ℕ} (hij : i≤j) : L.M i ∣ L.M j :=
  prod_dvd_prod_of_subset _ _ _ (range_mono hij)

lemma dig_low_eq (L : Layout) (n z s : ℕ) (hs : s<n) : L.dig s (z%L.M n) = L.dig s z := by
  simp only [Layout.dig,← Nat.mod_mul_right_div_self,← succSize, Nat.mod_mod_of_dvd _ (dividesSize L (Nat.succ_le_iff.mpr hs))]

lemma dig_high_eq (L : Layout) (n z : ℕ) : L.dig n z = (z % L.M (n+1)) / L.M n := by
  simp [Layout.dig, succSize, Nat.mod_mul_right_div_self]

def finmod (m : ℕ) (hm : 0 < m) (z : ℕ) : Fin m := ⟨z%m, Nat.mod_lt _ hm⟩

def prePred (L : Layout) (b n : ℕ) (A : ℕ → Prop) (P : ℕ → ℕ → Prop) (a : ℕ) : Prop :=
  A (a % L.M b) ∧ ∀ s ∈ Ico b n, P s (L.dig s a)

noncomputable def preCount (L : Layout) (b n : ℕ) (A B : ℕ → Prop) (P Q : ℕ → ℕ → Prop)
    (t : ℕ) (c d : Bit) : ℕ :=
  cnt (fun a => prePred L b n A P a.val) (fun a => prePred L b n B Q a.val)
      (finmod _ (L.M_pos n) t) c d

lemma prePred_step (L : Layout) (b n : ℕ) (hbn : b≤n) (A : ℕ → Prop) (P : ℕ → ℕ → Prop) (z : ℕ) :
    prePred L b (n+1) A P z ↔ prePred L b n A P (z%L.M n) ∧ P n (L.dig n z) := by
  unfold prePred; simp only [Nat.mod_mod_of_dvd _ (dividesSize L hbn)]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨h₁, fun s hs => ?_⟩,h₂ _ (mem_Ico.mpr ⟨hbn, Nat.lt_succ_self _⟩)⟩
    rw [dig_low_eq _ _ _ _ (mem_Ico.mp hs).2]
    exact h₂ _ (mem_Ico.mpr ⟨(mem_Ico.mp hs).1, (mem_Ico.mp hs).2.trans (Nat.lt_succ_self _)⟩)
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨h₁,fun s hs => ?_⟩
    have H := mem_Ico.mp hs
    rcases (Nat.le_of_lt_succ H.2).lt_or_eq with h | rfl
    · simpa only [dig_low_eq _ _ _ _ h] using h₂ s (mem_Ico.mpr ⟨H.1,h⟩)
    · exact h₃

lemma cnt_cast {m m' : ℕ} (e : m=m') (P Q : Fin m → Prop) (P' Q' : Fin m' → Prop)
    (t : Fin m) (t' : Fin m') (ht : t.val=t'.val) (c d : Bit)
    (hP : ∀ x : Fin m, P x ↔ P' (Fin.cast e x)) (hQ : ∀ x : Fin m, Q x ↔ Q' (Fin.cast e x)) :
    cnt P Q t c d = cnt P' Q' t' c d := by
  subst m'; obtain rfl : t=t' := Fin.ext ht
  have rP : P=P' := funext fun i => propext (hP i)
  have rQ : Q=Q' := funext fun i => propext (hQ i)
  rw [rP,rQ]

lemma preCount_step (L : Layout) (b n : ℕ) (hbn : b≤n) (A B : ℕ → Prop) (P Q : ℕ → ℕ → Prop)
    (t : ℕ) (c d : Bit) :
    preCount L b (n+1) A B P Q t c d = ∑ v : Bit,
      preCount L b n A B P Q t c v *
      cnt (fun a => P n a.val) (fun a => Q n a.val)
        (⟨L.dig n t,Nat.mod_lt _ (Nat.zero_lt_one.trans (L.slot n).size_gt_one)⟩ : Fin (L.slot n).size) v d := by
  let m := L.M n
  let k := (L.slot n).size
  let T := finmod (m*k) (mul_pos (L.M_pos n) (Nat.zero_lt_one.trans (L.slot n).size_gt_one)) t
  let LP (X : ℕ→Prop) (R : ℕ→ℕ→Prop) := fun a : Fin m => prePred L b n X R a.val
  let HP (R : ℕ→ℕ→Prop) := fun a : Fin k => R n a.val
  have key (X : ℕ→Prop) (R : ℕ→ℕ→Prop) (x : Fin (L.M (n+1))) :
      prePred L b (n+1) X R x.val ↔ zipPred (LP X R) (HP R) (Fin.cast (succSize L n) x) := by
    rw [prePred_step L b n hbn]
    unfold zipPred LP HP
    simp only [unpack_lo,unpack_hi, Fin.val_cast]
    rw [dig_high_eq L, Nat.mod_eq_of_lt x.isLt]
  have step : preCount L b (n+1) A B P Q t c d = cnt (zipPred (LP A P) (HP P)) (zipPred (LP B Q) (HP Q)) T c d := by
    apply cnt_cast (succSize L n)
    · simp [T,finmod,m,k,succSize]
    · exact key A P
    · exact key B Q
  have htlow : ((pack m k).symm T).1 = finmod m (L.M_pos n) t := by
    apply Fin.ext; simpa [T,finmod] using Nat.mod_mul_right_mod t m k
  have hthigh : ((pack m k).symm T).2 = ⟨L.dig n t,Nat.mod_lt _ (Nat.zero_lt_one.trans (L.slot n).size_gt_one)⟩ := by
    apply Fin.ext; simp [T,finmod,m,k,Layout.dig,Nat.mod_mul_right_div_self]
  rw [step,cnt_zip,htlow,hthigh]; rfl

end E66.Radix
