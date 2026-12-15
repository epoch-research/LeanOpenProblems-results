import Submission.Scale
import Submission.Mean

/-! High moments for a Dirichlet polynomial supported on primes. -/
noncomputable section
namespace E821
open Finset

/-- All tuples in a nonempty fiber are permutations of any one of them. -/
private lemma prime_fiber (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime) (s n : ℕ) :
    #{x : Fin s → S | (∏ i, (x i : ℕ)) = n} ≤ s.factorial := by
  let T := univ.filter fun x : Fin s → S => (∏ i, (x i : ℕ)) = n
  let g (x : Fin s → S) := (univ : Finset (Fin s)).toList.map fun i => (x i : ℕ)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  have perm (x : Fin s → S) (hx : x ∈ T) : (g x).Perm n.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · rw [show (g x).prod = ∏ i, (x i : ℕ) from prod_map_toList _ _]
      exact (mem_filter.mp hx).2
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact hpr _ (x i).property
  refine (card_le_card_of_injOn (t := (g z).permutations.toFinset) g ?_ ?_).trans
    ((List.toFinset_card_le _).trans ?_)
  · intro x hx
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((perm x hx).trans (perm z hz).symm))
  · intro x _ y _ hxy
    funext i
    exact Subtype.ext (List.map_inj_left.mp hxy i (mem_toList.mpr (mem_univ i)))
  · simp [g, List.length_permutations]

private lemma mch_prod (P : ℝ) (m : ℤ) {s : ℕ} (x : Fin s → ℕ) (hx : ∀ i, 0 < x i)
    (t : Finset (Fin s)) : mch P m (∏ i ∈ t, x i) = ∏ i ∈ t, mch P m (x i) := by
  induction t using Finset.induction_on with
  | empty => simp [mch]
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi, mch_mul _ _ (hx i) (prod_pos fun j _ => hx j), ih]

private lemma prime_moment {P : ℝ} {J R H q s U : ℕ} (ok : BoxOK P J R H q s U)
    (S : Finset ℕ) (hs : S ⊆ dy J) (hpr : ∀ p ∈ S, p.Prime) :
    (∑ m ∈ modes (R*H), ‖dir P S (fun _ => 1) m ^ s‖^2) ≤
      P^4 * (2*(J:ℝ))^s * (s.factorial * (J:ℝ)^s) := by
  let X := (2*J)^s
  let g (x : Fin s → S) := ∏ i, (x i : ℕ)
  let F (n : ℕ) := univ.filter fun x : Fin s → S => g x = n
  let A (n : ℕ) : ℂ := (F n).card
  have hmap : ∀ x ∈ (univ : Finset (Fin s → S)), g x ∈ Icc 1 X := by
    intro x _
    refine mem_Icc.mpr ⟨prod_pos fun i _ => (hpr _ (x i).property).pos, ?_⟩
    calc
      _ ≤ ∏ _i : Fin s, 2*J := prod_le_prod (fun _ _ => Nat.zero_le _)
        fun i _ => (mem_Ico.mp (hs (x i).property)).2.le
      _ = X := by simp [X]
  have fold (m : ℤ) : dir P S (fun _ => 1) m ^ s = dir P (Icc 1 X) A m := by
    calc
      _ = ∏ _i : Fin s, ∑ p : S, mch P m p := by
        rw [prod_const, card_univ, Fintype.card_fin, ← attach_eq_univ, sum_attach]
        simp [dir]
      _ = ∑ x : Fin s → S, ∏ i, mch P m (x i) :=
        Fintype.prod_sum (fun (_ : Fin s) (p : S) => mch P m p)
      _ = ∑ x : Fin s → S, mch P m (g x) := sum_congr rfl fun x _ =>
        (mch_prod P m (fun i => (x i : ℕ)) (fun i => (hpr _ (x i).property).pos) univ).symm
      _ = ∑ n ∈ Icc 1 X, ∑ x ∈ F n, mch P m (g x) := (sum_fiberwise_of_maps_to hmap _).symm
      _ = _ := by
        refine sum_congr rfl fun n _ => ?_
        calc
          _ = ∑ _x ∈ F n, mch P m n := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
          _ = A n * mch P m n := by rw [sum_const, nsmul_eq_mul]
  have energy : (∑ n ∈ Icc 1 X, ‖A n‖^2) ≤ s.factorial * (J:ℝ)^s := by
    calc
      _ ≤ ∑ n ∈ Icc 1 X, (s.factorial:ℝ) * (F n).card := by
        refine sum_le_sum fun n _ => ?_
        simp only [A, Complex.norm_natCast, sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prime_fiber S hpr s n)) (by positivity)
      _ = (s.factorial:ℝ) * (S.card:ℝ)^s := by
        unfold F
        rw [← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmap]
        simp
      _ ≤ _ := by gcongr; exact (card_le_card hs).trans_eq (dy_card _)
  have ht : R*H ≤ X := ok.hpw.trans (Nat.pow_le_pow_left (by omega) _)
  have hX : 1 ≤ X := by have hj : 0 < J := ok.hj; change 0 < (2*J)^s; positivity
  simp_rw [fold]
  refine (log_mean _ _ X ok.hp ok.hsl ht hX _ (Subset.refl _) A).trans ?_
  rw [show (X:ℝ) = (2*(J:ℝ))^s by simp [X]]
  exact mul_le_mul_of_nonneg_left energy (by positivity)

theorem prime_exc {P : ℝ} {J R H q s U : ℕ} (ok : BoxOK P J R H q s U)
    (S : Finset ℕ) (hs : S ⊆ dy J) (hpr : ∀ p ∈ S, p.Prime) :
    ((#{m ∈ modes (R*H) | (J:ℝ)/P^150 < ‖dir P S (fun _ => 1) m‖} : ℕ):ℝ) ≤ U := by
  have hp : 0 < P := by linarith [ok.hp]
  have hj : 0 < J := ok.hj
  let E := (modes (R*H)).filter fun m => (J:ℝ)/P^150 < ‖dir P S (fun _ => 1) m‖
  apply le_of_mul_le_mul_right _ (show 0 < ((J:ℝ)/P^150)^(2*s) by positivity)
  calc
    _ = ∑ _m ∈ E, ((J:ℝ)/P^150)^(2*s) := by simp only [E, sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ E, ‖dir P S (fun _ => 1) m ^ s‖^2 := by
      refine sum_le_sum fun m hm => ?_
      rw [norm_pow, ← pow_mul, Nat.mul_comm s 2]
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hm).2.le _
    _ ≤ ∑ m ∈ modes (R*H), ‖dir P S (fun _ => 1) m ^ s‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      refine (prime_moment ok S hs hpr).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ok.hu (by positivity))
      have hf : (s.factorial:ℝ) ≤ P^s := by
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ok.hsp s)
        exact_mod_cast Nat.factorial_le_pow s
      have h1 : 1 ≤ P := by linarith [ok.hp]
      have h2 : (2:ℝ)^s ≤ P^s := pow_le_pow_left₀ (by norm_num) (by linarith [ok.hp]) _
      have hfpos := Nat.factorial_pos s
      grow [hf, h2, h1, le_self_pow₀ h1 (Nat.ne_of_gt ok.hs)]

end E821
