import Submission.Erdos713.BoolNetCommon
/-! Converting nearly commuting rows into a partial, nearly closed multiplication table. -/
namespace Erdos713.BoolNet
open Finset
open scoped Classical
variable {X : Type*} [Fintype X] [Nonempty X]

private noncomputable def errInd (a b : X) : ℝ := if a=b then 0 else 1
private lemma err_tri (a b c : X) : errInd a c ≤ errInd a b + errInd b c := by
  by_cases h : a=b <;> by_cases h' : b=c <;> simp_all [errInd]
  split <;> norm_num
private lemma err_perm (p : Equiv.Perm X) (a b : X) : errInd (p a) (p b) = errInd a b := by
  simp [errInd]
private lemma av_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun x _ ↦ hf x) (by positivity)
private lemma av_mono {f g : X→ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (by positivity)
private lemma av_add (f g : X → ℝ) : avg (fun x ↦ f x+g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]
private lemma av_const (c : ℝ) : avg (fun _ : X ↦ c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg,nsmul_eq_mul,h]
private lemma av_perm (p : Equiv.Perm X) (f : X→ℝ) : avg (fun x ↦ f (p x)) = avg f := by
  rw [avg,Equiv.sum_comp,avg]
private lemma av_swap (f : X → X → ℝ) : avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) := by
  simp only [avg, ← sum_div]; rw [sum_comm]

private theorem av_assoc (L : X → Equiv.Perm X) :
    avg (fun x ↦ avg fun y ↦ ham (L (L x y)) (L x * L y)) ≤
    2 * avg (fun x ↦ avg fun y ↦ errInd (L x y) (L y x)) +
    avg (fun x ↦ avg fun y ↦ ham (L x * L y) (L y * L x)) := by
  let A x y z := errInd (L (L x y) z) (L z (L x y))
  let B x y z := errInd (L z (L x y)) (L x (L z y))
  let C (_x y z : X) := errInd (L z y) (L y z)
  have hP x y z : errInd (L (L x y) z) (L x (L y z)) ≤ A x y z + B x y z + C x y z := by
    dsimp [A,B,C]
    have h1 := err_tri (L (L x y) z) (L z (L x y)) (L x (L y z))
    have h2 := err_tri (L z (L x y)) (L x (L z y)) (L x (L y z))
    rw [err_perm] at h2
    linarith
  have hA : avg (fun x ↦ avg fun y ↦ avg fun z ↦ A x y z) = avg (fun x ↦ avg fun y ↦ errInd (L x y) (L y x)) := by
    dsimp [A]; simp_rw [av_perm (L _) (fun w ↦ avg fun z ↦ errInd (L w z) (L z w))]; exact av_const _
  have hB : avg (fun x ↦ avg fun y ↦ avg fun z ↦ B x y z) = avg (fun x ↦ avg fun z ↦ ham (L x * L z) (L z * L x)) := by
    apply congrArg avg; funext x; rw [av_swap]; apply congrArg avg; funext z
    change avg (fun y ↦ errInd (L z (L x y)) (L x (L z y))) = avg (fun y ↦ errInd (L x (L z y)) (L z (L x y)))
    simp_rw [errInd, eq_comm (a := L z _) (b := L x _)]
  have hC : avg (fun x ↦ avg fun y ↦ avg fun z ↦ C x y z) = avg (fun x ↦ avg fun y ↦ errInd (L x y) (L y x)) := by
    dsimp [C]; rw [av_const, av_swap]
  calc
    _ ≤ avg (fun x ↦ avg (fun y ↦ avg fun z ↦ A x y z + B x y z + C x y z)) :=
      av_mono fun x ↦ av_mono fun y ↦ av_mono fun z ↦ hP x y z
    _ = _ := by simp only [av_add,hA,hB,hC]; ring

private lemma exists_le_av (f : X → ℝ) : ∃ x, f x ≤ avg f := by
  have hsum : (∑ x, f x) = ∑ _ : X, avg f := by
    have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul,avg]; field_simp
  obtain ⟨x,-,hx⟩ := exists_le_of_sum_le univ_nonempty hsum.le
  exact ⟨x,hx⟩

private theorem extract_anchor (t : NormRows X) :
    ∃ p : Equiv.Perm X, let L := fun i ↦ t.S (p.symm i)
      avg (fun i ↦ avg fun j ↦ ham (L i * L j) (L (L i j))) ≤ (1:ℝ)/10^22 := by
  classical
  let A (o : X) := avg fun i ↦ avg fun j ↦ errInd (t.S i (t.S j o)) (t.S j (t.S i o))
  let B (o : X) := miss fun i ↦ t.filled i o
  have hmA : avg A ≤ (1:ℝ)/10^24 := by
    calc
      avg A = avg (fun i ↦ avg fun j ↦ ham (t.S i * t.S j) (t.S j * t.S i)) := by
        unfold A; rw [av_swap]; apply congrArg avg; funext i; rw [av_swap]; rfl
      _ ≤ _ := t.comm_err
  have hmB : avg B ≤ (1:ℝ)/10^24 := by
    convert t.holes using 1
    unfold B miss; rw [av_swap]
  obtain ⟨o,ho⟩ := exists_le_av fun o ↦ A o+B o
  rw [av_add] at ho
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun z : {i // t.filled i o} ↦ (z : X))
    (fun z : {i // t.filled i o} ↦ t.S z.val o) Subtype.val_injective
    (fun a b h ↦ Subtype.ext <| t.col_inj a.prop b.prop h)
  have hpm (i : X) (hi : t.filled i o) : p i = t.S i o := hp ⟨i,hi⟩
  let L i := t.S (p.symm i)
  have ht i j : errInd (t.S i (p j)) (t.S j (p i)) ≤ errInd (t.S i (t.S j o)) (t.S j (t.S i o)) +
      (if t.filled i o then 0 else 1) + (if t.filled j o then 0 else 1) := by
    by_cases hi : t.filled i o <;> by_cases hj : t.filled j o
    · simp [hpm _ hi,hpm _ hj,hi,hj]
    all_goals
      simp [errInd,hi,hj] <;> (split_ifs <;> norm_num)
  have ht' : avg (fun i ↦ avg fun j ↦ errInd (L i j) (L j i)) ≤ A o + B o + B o := by
    calc
      _ = avg (fun i ↦ avg fun j ↦ errInd (t.S i (p j)) (t.S j (p i))) := by
        rw [← av_perm p (fun i ↦ avg fun j ↦ errInd (L i j) (L j i))]; apply congrArg avg; funext i
        rw [← av_perm p (fun j ↦ errInd (L (p i) j) (L j (p i)))]; simp [L]
      _ ≤ avg (fun i ↦ avg fun j ↦ errInd (t.S i (t.S j o)) (t.S j (t.S i o)) +
          (if t.filled i o then 0 else 1) + (if t.filled j o then 0 else 1)) := av_mono fun i ↦ av_mono <| ht i
      _ = _ := by dsimp only [A,B,miss]; simp only [av_add,av_const]
  have hcm : avg (fun i ↦ avg fun j ↦ ham (L i * L j) (L j * L i)) ≤ (1:ℝ)/10^24 := by
    convert t.comm_err using 1
    have h (i : X) := av_perm p.symm (fun j ↦ ham (t.S i * t.S j) (t.S j * t.S i))
    dsimp [L]; simp_rw [h]; exact av_perm p.symm (fun i ↦ avg fun j ↦ ham (t.S i * t.S j) (t.S j * t.S i))
  refine ⟨p, ?_⟩
  change avg (fun i ↦ avg fun j ↦ ham (L i * L j) (L (L i j))) ≤ _
  have hrw (u v : Equiv.Perm X) : ham u v = ham v u := by unfold ham miss; simp_rw [eq_comm (a := u _) (b := v _)]
  simp_rw [hrw (L _ * L _) (L _)]
  have h := av_assoc L
  have hA : 0 ≤ A o := av_nonneg fun i ↦ av_nonneg fun j ↦ by unfold errInd; split <;> norm_num
  linarith

private lemma miss_nonneg' (P : X → Prop) : 0 ≤ miss P :=
  av_nonneg fun x ↦ by change 0 ≤ (if P x then (0:ℝ) else 1); split <;> norm_num
private lemma ham_nonneg' (p q : Equiv.Perm X) : 0 ≤ ham p q := miss_nonneg' _
private lemma av_scale' (a : ℝ) (f : X→ℝ) : avg (fun i ↦ a * f i) = a * avg f := by
  simp only [avg, ← mul_sum]; ring
private lemma markov' (f : X → ℝ) (t : ℝ) (ht : 0 < t) (hf : ∀ i, 0 ≤ f i) :
    miss (fun i ↦ f i ≤ t) ≤ avg f / t := by
  rw [le_div_iff₀ ht, miss, mul_comm, ← av_scale' t]
  apply av_mono; intro x; split_ifs with h <;> simp_all <;> linarith
private lemma card_large' {P : X→Prop} {a b : ℕ} (hb : 0 < b)
    (h : miss P ≤ 1 - a/(b : ℝ)) : a * Fintype.card X ≤ b * (univ.filter P).card := by
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have heq : miss P = 1 - ((univ.filter P).card : ℝ)/(Fintype.card X) := by
    rw [miss,avg, Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    apply (div_eq_iff hc.ne').2
    field_simp
    have ht (i : X) : (if P i then (0:ℝ) else 1) + (if P i then (1:ℝ) else 0) = 1 := by split_ifs <;> norm_num
    have hs := sum_congr (s₁ := (univ : Finset X)) rfl fun i _ ↦ ht i
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
    linarith
  rw [heq] at h
  have hh : a/(b:ℝ) ≤ ((univ.filter P).card:ℝ)/(Fintype.card X) := by linarith
  rw [div_le_div_iff₀ hbR hc, mul_comm _ (b:ℝ)] at hh
  exact_mod_cast hh

theorem NormRows.toGoodRows (t : NormRows X) : Nonempty (GoodRows X) := by
  classical
  obtain ⟨p,hAS⟩ := extract_anchor t
  let L i := t.S (p.symm i)
  let F i := t.filled (p.symm i)
  let E i j := ham (L i * L j) (L (L i j))
  change avg (fun i ↦ avg (E i)) ≤ _ at hAS
  let w i := miss (F i) + ham (L i * L i) 1 + avg (E i)
  have hmH : avg (fun i ↦ miss (F i)) ≤ (1:ℝ)/10^24 := by
    unfold F; rw [av_perm p.symm (fun i ↦ miss (t.filled i))]; exact t.holes
  have hmI : avg (fun i ↦ ham (L i * L i) 1) ≤ (1:ℝ)/10^24 := by
    unfold L; rw [av_perm p.symm (fun i ↦ ham (t.S i * t.S i) 1)]; exact t.inv_err
  have hm : avg w ≤ (1:ℝ)/10^20 := by dsimp [w]; rw [av_add,av_add]; linarith
  have hH i : 0 ≤ miss (F i) := miss_nonneg' _
  have hI i : 0 ≤ ham (L i * L i) 1 := ham_nonneg' _ _
  have hE i j : 0 ≤ E i j := ham_nonneg' _ _
  have hA i : 0 ≤ avg (E i) := av_nonneg (hE i)
  have hw i : 0 ≤ w i := add_nonneg (add_nonneg (hH _) (hI _)) (hA _)
  let ok i := w i ≤ (1:ℝ)/10^8
  let C := univ.filter ok
  have hok i : i ∈ C ↔ ok i := by simp [C]
  have hmC : miss ok ≤ (1:ℝ)/1000 := (markov' w _ (by norm_num) hw).trans (by linarith)
  refine ⟨⟨L,C,card_large' (a:=999) (b:=1000) (by norm_num) (by norm_num; linarith), ?_, ?_, ?_⟩⟩
  · intro i hi j hj h
    have hi := (hok i).mp hi; have hj := (hok j).mp hj; dsimp [ok,w] at hi hj
    let g x := if F i x then (0:ℝ) else 1
    let g' x := if F j x then (0:ℝ) else 1
    have hp (x : X) : (1:ℝ) ≤ errInd (L i x) (L j x) + g x + g' x := by
      by_cases hx : F i x <;> by_cases hx' : F j x
      · have hn : L i x ≠ L j x := fun he ↦ h <| p.symm.injective (t.col_inj hx hx' he)
        simp [g,g',errInd,hx,hx',hn]
      all_goals simp [g,g',errInd,hx,hx'] <;> split_ifs <;> norm_num
    have hp' := av_mono hp
    rw [av_const,av_add,av_add] at hp'
    change (1:ℝ) ≤ ham (L i) (L j) + miss (F i) + miss (F j) at hp'
    linarith [hA i,hA j,hI i,hI j]
  · intro i hi; have hi := (hok i).mp hi; dsimp [ok,w] at hi; linarith [hA i,hH i]
  · intro i hi
    have hi := (hok i).mp hi; dsimp [ok,w] at hi
    let gd j := ok j ∧ ok (L i j) ∧ E i j ≤ (1:ℝ)/1000
    let D := univ.filter gd
    have hmem j : j ∈ D ↔ gd j := by simp [D]
    refine ⟨D,fun j hj ↦ (hok j).mpr ((hmem j).mp hj).1,?_,L i,(L i).injective.injOn,?_⟩
    · have hm : miss (fun j ↦ E i j ≤ (1:ℝ)/1000) ≤ (1:ℝ)/1000 := (markov' (E i) _ (by norm_num) (hE i)).trans (by linarith [hA i,hI i,hH i])
      have hpp : miss gd ≤ miss ok + miss (fun j ↦ ok (L i j)) + miss (fun j ↦ E i j ≤ (1:ℝ)/1000) := by
        unfold miss; rw [← av_add, ← av_add]; apply av_mono; intro j
        dsimp [gd]; split_ifs <;> norm_num <;> tauto
      have hM : miss (fun j ↦ ok (L i j)) = miss ok := av_perm (L i) (fun j ↦ if ok j then (0:ℝ) else 1)
      convert! card_large' (P:=gd) (a:=995) (b:=1000) (by norm_num) (by rw [hM] at hpp; linarith) using 1
      congr 2; ext j; simp [D]
    · intro j hj; obtain ⟨_,h,h'⟩ := (hmem j).mp hj; exact ⟨(hok _).mpr h,h'⟩

end Erdos713.BoolNet
