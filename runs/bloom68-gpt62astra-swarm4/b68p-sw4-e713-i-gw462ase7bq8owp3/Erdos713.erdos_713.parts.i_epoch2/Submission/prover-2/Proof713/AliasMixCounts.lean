import Submission.Proof713.AliasMixTree

/-! Counts of exceptional pairs and triples, including alternative joins.
All counts concern actual labels in a simple graph (also across the point/line sides).
`defect` pays for both the counting measure and the common-neighbor multiplicity
of each defective pair, diagonals included. -/
open SimpleGraph Finset Function Filter
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq
variable {V : Type*} [Fintype V]

def badPairs (G : SimpleGraph V) : Finset (V × V) := univ.filter (fun e => bad G e.1 e.2)

def defect (G : SimpleGraph V) : ℕ := ∑ e ∈ badPairs G, (1 + cd G e.1 e.2)

@[simp] lemma mem_badPairs {G : SimpleGraph V} {a b : V} : (a,b) ∈ badPairs G ↔ bad G a b := by
  simp [badPairs]

lemma defect_spec (G : SimpleGraph V) : (badPairs G).card + (∑ e ∈ badPairs G, cd G e.1 e.2) = defect G := by
  simp [defect,sum_add_distrib]

def atyp (G : SimpleGraph V) : Finset V := univ.filter (fun a => ¬ typical G a)

lemma sum_rowBad (G : SimpleGraph V) : ∑ a, (rowBad G a).card = (badPairs G).card := by
  simp only [badPairs,rowBad,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]

lemma atyp_small (G : SimpleGraph V) : nv V * (atyp G).card ≤ 10 * defect G := by
  have h := sum_le_sum (s := atyp G) fun a ha =>
    le_of_lt (lt_of_not_ge (show ¬typical G a from (mem_filter.mp ha).2))
  rw [←mul_sum] at h
  have hs := sum_le_univ_sum_of_nonneg (s := atyp G) (fun a => Nat.zero_le (rowBad G a).card)
  rw [sum_rowBad] at hs
  have := defect_spec G
  have hh : (badPairs G).card ≤ defect G := by omega
  simpa [mul_comm] using h.trans (Nat.mul_le_mul_left 10 (hs.trans hh))

/-- Double counting with a signed weight on ordered endpoints. -/
lemma two_step_sum {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (u : V → V → A) :
    (∑ M, ∑ x ∈ nbr G M, ∑ y ∈ nbr G M, u x y) =
      ∑ x, ∑ y, (cd G x y) • u x y := by
  have rev (F : V → V → A) : (∑ M, ∑ x ∈ nbr G M, F M x) = ∑ x, ∑ M ∈ nbr G x, F M x := by
    apply sum_comm'; intro M x; simp [G.adj_comm]
  rw [rev]; apply sum_congr rfl; intro x _
  rw [show (∑ M ∈ nbr G x, ∑ y ∈ nbr G M, u x y) = ∑ y : V, ∑ M ∈ common G x y, u x y by
    apply sum_comm'; intro M y; simp [G.adj_comm M y, and_comm]]
  simp [cd]

lemma cd_row_le (G : SimpleGraph V) {D : ℕ} (hd : ∀ v, (nbr G v).card ≤ D) (x : V) :
    ∑ y, cd G x y ≤ D^2 := by
  have eq : (∑ y, ∑ M ∈ common G x y, 1) = ∑ M ∈ nbr G x, ∑ _y ∈ nbr G M, 1 := by
    apply sum_comm'; intro y M; simp [G.adj_comm M y, and_comm]
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at eq
  calc _ = ∑ M ∈ nbr G x, (nbr G M).card := eq
       _ ≤ ∑ _M ∈ nbr G x, D := sum_le_sum fun M _ => hd M
       _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right D (hd x)

lemma cd_total (G : SimpleGraph V) : (∑ x, ∑ y, cd G x y) = sqdeg G := by
  simpa [sqdeg,sq] using (two_step_sum G (fun _ _ => (1 : ℕ))).symm

/-- Defect is small when the Cauchy lower bound on the second moment is sharp. -/
theorem defect_bound (G : SimpleGraph V) {D : ℕ} (hd : ∀ v, (nbr G v).card ≤ D) :
    defect G + 2 * sqdeg G ≤ 4*(nv V)^2 + 6*exc G 2 + (3*D+1)*nv V := by
  have pt (x y : V) : (if bad G x y then 1+cd G x y else 0) + 2*cd G x y ≤
      4 + 6*(if x=y then 0 else cd G x y - 2) + (if y=x then 3*D+1 else 0) := by
    by_cases e : x=y
    · subst y; simp [bad,cd,common]; have := hd x; omega
    · by_cases hc : cd G x y = 2 <;> simp [bad,e,Ne.symm e,hc]; omega
  have := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => pt x y
  have heq : defect G = ∑ x, ∑ y, if bad G x y then 1+cd G x y else 0 := by
    rw [defect,badPairs,sum_filter,Fintype.sum_prod_type]
  rw [heq]; simp only [sum_add_distrib, ←mul_sum, cd_total, sum_const, card_univ, smul_eq_mul,
    sum_ite_eq',mem_univ,if_true] at this
  unfold exc nv; nlinarith only [this]

def Eplus (G : SimpleGraph V) (a y : V) : Prop := bad G a y ∨ ¬typical G y

def waste (G : SimpleGraph V) (a W : V) : ℕ := ((nbr G W).filter (Eplus G a)).card

def poor (G : SimpleGraph V) (t : ℕ) : Finset (V × V) :=
  univ.filter fun e => ∃ W ∈ common G e.1 e.2, t ≤ waste G e.1 W

/-- The number of candidate `y`s lost to bad rows or to atypicality is small
for all joins on all but a small set of sockets. -/
theorem poor_bound (G : SimpleGraph V) {D L : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (hL : D^2 ≤ L*nv V) (t : ℕ) :
    t * (poor G t).card ≤ D * ((1+10*L)*defect G) := by
  let Z (a x : V) := ∑ W ∈ common G a x, waste G a W
  have p (a x : V) (h : (a,x) ∈ poor G t) : t ≤ Z a x := by
    obtain ⟨W,hW,ht⟩ := (mem_filter.mp h).2
    exact ht.trans (single_le_sum (fun _ _ => Nat.zero_le _) hW)
  have h₁ : t*(poor G t).card ≤ ∑ a, ∑ x, Z a x := calc
    _ = ∑ _e ∈ poor G t, t := by simp [mul_comm]
    _ ≤ ∑ e ∈ poor G t, Z e.1 e.2 := sum_le_sum fun e he => p _ _ he
    _ ≤ ∑ e : V × V, Z e.1 e.2 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := Fintype.sum_prod_type _
  have swap (a : V) : (∑ x, Z a x) = ∑ W ∈ nbr G a, (nbr G W).card * waste G a W := by
    unfold Z; rw [show (∑ x, ∑ W ∈ common G a x, waste G a W) =
      ∑ W ∈ nbr G a, ∑ _x ∈ nbr G W, waste G a W by
      apply sum_comm'; intro x W; simp [G.adj_comm W x, and_comm]]; simp
  simp_rw [swap] at h₁
  have h₂ := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := nbr G a) fun W _ =>
    Nat.mul_le_mul_right (waste G a W) (hd W)
  simp only [←mul_sum] at h₂
  apply (h₁.trans h₂).trans; apply Nat.mul_le_mul_left
  let ind (a y : V) : ℕ := if Eplus G a y then 1 else 0
  have rev : (∑ a, ∑ W ∈ nbr G a, waste G a W) = ∑ W, ∑ a ∈ nbr G W, ∑ y ∈ nbr G W, ind a y := by
    simp only [ind,sum_boole,Nat.cast_id,waste]; apply sum_comm'; intro a W; simp [G.adj_comm]
  rw [rev,two_step_sum]
  have e (a y : V) : cd G a y • ind a y ≤
      (if bad G a y then cd G a y else 0) + (if y ∈ atyp G then cd G a y else 0) := by
    by_cases h : bad G a y <;> by_cases h' : typical G y <;> simp [ind,Eplus,atyp,h,h']
  have h₃ := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun y _ => e a y
  simp only [sum_add_distrib] at h₃; apply h₃.trans
  have hb : (∑ a, ∑ y, if bad G a y then cd G a y else 0) ≤ defect G := by
    have h := defect_spec G; simp only [badPairs,sum_filter,Fintype.sum_prod_type] at h; omega
  have ht : (∑ a, ∑ y : V, if y ∈ atyp G then cd G a y else 0) ≤ (atyp G).card * D^2 := by
    rw [sum_comm]; calc _ = ∑ y ∈ atyp G, ∑ a, cd G y a := by
                          simp only [sum_ite_irrel, sum_const_zero, ←sum_filter, filter_mem_eq_inter,
                            univ_inter];
                          exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => cd_comm G a y
                        _ ≤ ∑ _y ∈ atyp G, D^2 := sum_le_sum fun _ _ => cd_row_le G hd _
                        _ = _ := by simp
  have hh := (Nat.mul_le_mul_left (atyp G).card hL).trans_eq (by ac_rfl : (atyp G).card*(L*nv V) = L*(nv V*(atyp G).card))
  have hfin := Nat.mul_le_mul_left L (atyp_small G)
  nlinarith only [Nat.add_le_add hb (ht.trans (hh.trans hfin))]

end Erdos713.AliasLow
