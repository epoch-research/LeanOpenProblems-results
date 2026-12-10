import Submission.FarDigits

/-!
# Indexed interface to rolling-stage endpoint estimates
`Q j`, `place Q k`, and `digit Q j a` are the physical radix, total initial period, and
natural digit functions. Windows may be arbitrary: pass local *actual* left/right residue
supports (`L`, `R`), already treating passive/full/fixed choices at each slot.
-/
namespace Erdos66.FarDigits
open Finset

lemma period_append (l w : List Slot) : period (l++w)=period l*period w := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih, Nat.mul_assoc]

lemma eval_append (l w : List Slot) (b z) :
    eval (l++w) b z = eval l b z * eval w b (z / period l) := by
  induction l generalizing z with
  | nil => simp
  | cons s l h => simp [h, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg s.r), mul_assoc]

/-- An indexed data list, carrying its associated scalar upper bound. -/
lemma row_paired_le (l : List (Slot × ℝ)) (n : ℤ)
    (hu : ∀ e ∈ l, ∀ t, e.1.row t ≤ e.2) :
    row (l.map Prod.fst) n ≤ (l.map Prod.snd).prod := by
  induction l generalizing n with
  | nil => simp [row]
  | cons e l ih =>
    let s := e.1
    have hull (j) (hj : j∈l) := hu j (List.mem_cons_of_mem _ hj)
    have hn : 0 ≤ (l.map Prod.snd).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨e',he,rfl⟩ := List.mem_map.mp hy
      exact le_trans (Finset.sum_nonneg fun _ _ => mul_nonneg (e'.1.nn _ _) (e'.1.nn _ _))
        (hull e' he 0)
    simp only [List.map_cons, row_cons, List.prod_cons]
    calc
      _ ≤ ∑ a ∈ range s.r, s.wt false a * s.wt true ((n-a)%s.r) * (l.map Prod.snd).prod :=
        sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
          (ih _ hull) (mul_nonneg (s.nn _ _) (s.nn _ _))
      _ = s.row n * (l.map Prod.snd).prod := by rw [Slot.row, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hu e (by simp) n) hn

/-- Cumulative place value; zero is a legitimate formal input but never used by actual slots. -/
def place (q : ℕ → ℕ) (j : ℕ) := ∏ i ∈ range j, q i

def digit (q : ℕ → ℕ) (j a : ℕ) := a / place q j % q j

noncomputable def ofSets (q : ℕ) (hq : 0<q) (L R : Finset ℕ) : Slot where
  r := q
  pos := hq
  wt b t := if t.toNat ∈ (if b then R else L) then 1 else 0
  nn b t := by split_ifs <;> norm_num

/-- Integer-residue test for one candidate digit; the negative right offset is reduced first. -/
def cyclicHits (q : ℕ) (L R : Finset ℕ) (t : ℤ) :=
  ((range q).filter fun a => a∈L ∧ ((t-a)%q).toNat∈R).card

@[simp] lemma ofSets_row (q) (hq) (L R) (t) :
    (ofSets q hq L R).row t = cyclicHits q L R t := by
  classical
  simp only [Slot.row, ofSets, Bool.false_eq_true, if_false, if_true, Int.toNat_natCast,
    cyclicHits, Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

section Indexed
variable (q : ℕ→ℕ) (hq : ∀ j, 0<q j) (L R : ℕ→Finset ℕ)

noncomputable def arr (m : ℕ) : List Slot :=
  (List.range m).map fun i => ofSets (q i) (hq i) (L i) (R i)

@[simp] lemma period_arr (m) : period (arr q hq L R m) = place q m := by
  induction m with
  | zero => simp [arr, place]
  | succ m ih =>
    change period ((List.range (m+1)).map _) = _
    rw [List.range_succ, List.map_append, period_append]
    change period (arr q hq L R m) * _ = _
    rw [ih]; simp [place,Finset.prod_range_succ,ofSets]

lemma eval_arr (b : Bool) (m a : ℕ) :
    eval (arr q hq L R m) b a =
    ∏ j ∈ range m, if digit q j a ∈ (if b then R j else L j) then 1 else 0 := by
  induction m with
  | zero => simp [arr]
  | succ m ih =>
    rw [arr, List.range_succ, List.map_append, eval_append, Finset.prod_range_succ]
    simp only [List.map_cons, List.map_nil, eval_cons, eval_nil, mul_one]
    change eval (arr q hq L R m) b a * _ = _
    rw [ih]
    congr 1
    change (ofSets (q m) _ (L m) (R m)).wt b ((a:ℤ) / period (arr q hq L R m) % q m) = _
    rw [period_arr]
    simp only [ofSets, ← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast, digit]
    rfl

lemma eval_arr_one (b : Bool) (m a : ℕ)
    (ha : ∀ j < m, digit q j a ∈ (if b then R j else L j)) :
    eval (arr q hq L R m) b a = 1 := by
  rw [eval_arr, Finset.prod_eq_one]
  exact fun j hj => if_pos (ha j (Finset.mem_range.mp hj))

lemma row_arr_le (U : ℕ→ℝ) (m : ℕ)
    (hu : ∀ j < m, ∀ t : ℤ, (cyclicHits (q j) (L j) (R j) t : ℝ) ≤ U j) (n : ℤ) :
    row (arr q hq L R m) n ≤ ∏ j ∈ range m, U j := by
  let a := (List.range m).map (fun j => (ofSets (q j) (hq j) (L j) (R j), U j))
  have h := row_paired_le a n (by
    intro e he t
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    simpa using hu j (List.mem_range.mp hj) t)
  have hr : (List.range m).toFinset = range m := by ext; simp
  simpa [a,arr,List.map_map,Function.comp_def,← List.prod_toFinset _ List.nodup_range,hr] using h

include hq in
/-- Counting form of the far-slab estimate. The top test may be ANY `Finset` of digits
 of the whole upper quotient on either side. An upper digit may be fixed, unrestricted,
 or subject to a partial interval section of a chart; apply the bound with `ok` encoding
 these allowed pairs, which can also be non-product. -/
lemma slab_card_le (m n t : ℕ) (U : ℕ→ℝ) (B : ℝ)
    (hu : ∀ j < m, ∀ z : ℤ, (cyclicHits (q j) (L j) (R j) z : ℝ) ≤ U j)
    (ok : ℤ→ℤ→Prop) [DecidableRel ok]
    (hb : ∀ z : ℤ, (((range t).filter fun (i:ℕ) => ok i (z-i)).card : ℝ) ≤ B)
    (S : Finset ℕ) (hst : ∀ a∈S, a < t * place q m)
    (hsn : ∀ a∈S, a ≤ n)
    (hslo : ∀ a∈S, ∀ j < m, digit q j a ∈ L j ∧ digit q j (n-a) ∈ R j)
    (hshi : ∀ a∈S, ok (a / place q m : ℕ) ((n-a) / place q m : ℕ)) :
    (S.card : ℝ) ≤ (∏ j ∈ range m, U j) * B := by
  classical
  let l := arr q hq L R m
  let P := period l
  have hP : P = place q m := period_arr ..
  have hne : (P : ℤ) ≠ 0 := by exact_mod_cast (period_pos l).ne'
  let A (a : ℕ) : ℝ := eval l false a * eval l true ((n:ℤ)-a) *
    (if ok ((a:ℤ)/P) (((n:ℤ)-a)/P) then 1 else 0)
  have hA (a : ℕ) : 0 ≤ A a := by
    apply mul_nonneg (mul_nonneg (eval_nonneg ..) (eval_nonneg ..))
    split <;> norm_num
  have h1 (a) (ha : a∈S) : A a=1 := by
    have hright : ((n:ℤ)-(a:ℤ)) = ↑(n-a) := (Int.natCast_sub (hsn a ha)).symm
    have hl := eval_arr_one q hq L R false m a (fun j hj => (hslo a ha j hj).1)
    have hr := eval_arr_one q hq L R true m (n-a) (fun j hj => (hslo a ha j hj).2)
    dsimp only [A]; rw [hright, show l=arr q hq L R m by rfl, hl, hr, hP,
      ←Int.natCast_ediv, ←Int.natCast_ediv, if_pos (hshi a ha)]
    norm_num
  have h0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hb 0)
  calc
    _ = ∑ a ∈ S, A a := by simp [sum_congr rfl h1]
    _ ≤ ∑ a ∈ range (t*P), A a := sum_le_sum_of_subset_of_nonneg
      (fun a ha => mem_range.mpr (hP ▸ hst a ha)) (fun a _ _ => hA a)
    _ = ∑ j ∈ range P, eval l false j * eval l true ((n:ℤ)-j) *
        (((range t).filter fun (i:ℕ) => ok i (((n:ℤ)-j)/P -i)).card : ℕ) := by
      rw [sum_range_split]
      refine sum_congr rfl fun j hj => ?_
      have hj' : (j : ℤ) < P := by exact_mod_cast mem_range.mp hj
      have hjd : (j :ℤ)/P=0 := Int.ediv_eq_zero_of_lt (by positivity) hj'
      rw [Finset.card_filter]; push_cast
      rw [Finset.mul_sum]; refine sum_congr rfl fun i hi => ?_
      dsimp only [A]; push_cast
      rw [show (n:ℤ)-(↑j+(i:ℤ)*(P:ℤ)) = ((n:ℤ)-j)+(-(i:ℤ))*P by ring]
      rw [Int.add_mul_ediv_right _ _ hne, Int.add_mul_ediv_right _ _ hne, hjd, zero_add]
      simp only [show P = period l by rfl, eval_add_mul, sub_eq_add_neg]
    _ ≤ ∑ a ∈ range P, eval l false a * eval l true ((n:ℤ)-a) * B :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb _)
        (mul_nonneg (eval_nonneg ..) (eval_nonneg ..))
    _ = row l n * B := by rw [row, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_arr_le q hq L R U m hu n) h0
include hq in
/-- In a prescribed top block every digit below `m` is counted for at most one upper
choice. Used for a fixed *old* key, for which the small summand's high quotient is fixed.
No top bound or dyadic decomposition is needed. -/
lemma block_card_le (m n h : ℕ) (U : ℕ → ℝ)
    (hu : ∀ j < m, ∀ z : ℤ, (cyclicHits (q j) (L j) (R j) z : ℝ) ≤ U j)
    (S : Finset ℕ) (hcell : ∀ a∈S, a / place q m = h)
    (hsn : ∀ a∈S, a ≤ n)
    (hslo : ∀ a∈S, ∀ j < m, digit q j a ∈ L j ∧ digit q j (n-a) ∈ R j) :
    (S.card : ℝ) ≤ ∏ j ∈ range m, U j := by
  have hpos : 0 < place q m := (period_arr q hq L R m) ▸ (period_pos _)
  simpa only [mul_one] using slab_card_le q hq L R m n (h+1) U 1 hu
    (fun x _ => x=(h:ℤ)) (fun z => by simp)
    S (fun a ha => (Nat.div_lt_iff_lt_mul hpos).1 ((hcell a ha).symm ▸ Nat.lt_succ_self h))
    hsn hslo (fun a ha => by exact_mod_cast hcell a ha)
end Indexed

lemma cyclicHits_le_left (q : ℕ) (L R : Finset ℕ) (z : ℤ) :
    cyclicHits q L R z ≤ L.card := Finset.card_le_card fun _ ha => (Finset.mem_filter.mp ha).2.1

lemma cyclicHits_le_radix (q : ℕ) (L R : Finset ℕ) (z : ℤ) :
    cyclicHits q L R z ≤ q := le_trans (Finset.card_filter_le ..) (le_of_eq <| Finset.card_range q)

lemma cyclicHits_le_right (q : ℕ) (L R : Finset ℕ) (z : ℤ) : cyclicHits q L R z ≤ R.card := by
  rcases q with _|q
  · simp [cyclicHits]
  apply Finset.card_le_card_of_injOn (fun a : ℕ => ((z-a)%(q+1:ℕ)).toNat)
  · exact fun a ha => (Finset.mem_filter.mp ha).2.2
  · intro a ha b hb hab
    obtain ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    obtain hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hqpos : (0:ℤ)<(q+1:ℕ) := by positivity
    have hm : (z-(a:ℤ)) % (q+1:ℕ) = (z-(b:ℤ)) % (q+1:ℕ) := by
      dsimp only at hab
      have ha0 := Int.emod_nonneg (z-(a:ℤ)) hqpos.ne'
      have hb0 := Int.emod_nonneg (z-(b:ℤ)) hqpos.ne'
      omega
    have hd : ((q+1:ℕ):ℤ) ∣ ((a:ℤ)-b) := by
      have hd := Int.modEq_iff_dvd.mp (show z-(a:ℤ) ≡ z-(b:ℤ) [ZMOD (q+1:ℕ)] from hm)
      convert hd using 1; ring
    have hlt : |(a:ℤ)-b| < (q+1:ℕ) := by rw [abs_lt]; omega
    have hzero : (a:ℤ)-b=0 := by
      by_contra hz
      have hdabs : ((q+1:ℕ):ℤ) ∣ |(a:ℤ)-b| := by
        by_cases ht : 0 ≤ (a:ℤ)-b
        · rwa [abs_of_nonneg ht]
        · rwa [abs_of_neg (lt_of_not_ge ht), dvd_neg]
      exact hlt.not_ge (Int.le_of_dvd (abs_pos.mpr hz) hdabs)
    omega
end Erdos66.FarDigits
