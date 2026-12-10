import Submission.ClassesHitting
import Submission.ClassesCounting
import Submission.ClassesBounds

/-! # A reserve of distinct common neighbors

All pairs in `U` of codegree at least `n^.90` are treated simultaneously,
not only pairs belonging to the same class. Each of `⌈n^.80⌉` rounds adds
at most `⌊n^.15⌋` vertices.
-/

namespace EG.Classes

open Filter

universe u

variable {V : Type*} [DecidableEq V]

theorem commonNb_restrict {R U : Finset V} (h : R ⊆ U) (E : ES V) (x y : V) :
    commonNb R E x y = commonNb U E x y ∩ R := by
  ext v
  simp only [commonNb, nb, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hv, hx⟩, _, hy⟩; exact ⟨⟨⟨h hv,hx⟩,h hv,hy⟩,hv⟩
  · rintro ⟨⟨⟨_,hx⟩,_,hy⟩,hv⟩; exact ⟨⟨hv,hx⟩,hv,hy⟩

theorem commonNb_mono {R H : Finset V} (h : R ⊆ H) (E : ES V) (x y : V) :
    commonNb R E x y ⊆ commonNb H E x y := Finset.inter_subset_inter
      (Finset.filter_subset_filter _ h) (Finset.filter_subset_filter _ h)

/-- For large `n`, every pair in `U` with at least `n^.90` common neighbors
has at least `n^.80` of them in a single reserve of size at most `2 n^.95`. -/
theorem exists_codegree_reserve : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V), U.card = n →
    ∃ R ⊆ U, (R.card : ℝ) ≤ 2 * (n : ℝ) ^ (0.95 : ℝ) ∧
      ∀ x ∈ U, ∀ y ∈ U, (n : ℝ) ^ (0.90 : ℝ) ≤ (commonNb U E x y).card →
        (n : ℝ) ^ (0.80 : ℝ) ≤ (commonNb R E x y).card := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_rpow_le 4 (show (0.80 : ℝ) < 0.90 by norm_num),
    eventually_geometric_cutoff (p := 2) (a := 0.10) (b := 0.15)
      (by norm_num) (by norm_num) (by norm_num)] with n hn hgap hcut
  intro V _ U E hc
  classical
  let N := fun (p : V × V) => commonNb U E p.1 p.2
  let T := (U ×ˢ U).filter fun p => (n : ℝ) ^ (0.90 : ℝ) ≤ (N p).card
  let f := (n : ℝ) ^ (-0.10 : ℝ)/2
  let k := ⌊(n : ℝ) ^ (0.15 : ℝ)⌋₊
  let m := ⌈(n : ℝ) ^ (0.80 : ℝ)⌉₊
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hf0 : 0 < f := by dsimp [f]; positivity
  have hf1 : f ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hn1 (show (-0.10 : ℝ) ≤ 0 by norm_num)
    dsimp only [f]; linarith
  have htc : (T.card : ℝ) ≤ (n : ℝ)^(2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_product .. |>.trans (by rw [hc]))
  have hk : (T.card : ℝ)*(1-f)^k < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right htc (pow_nonneg (sub_nonneg.mpr hf1) _)) hcut
  have hm : (m : ℝ) ≤ 2*(n : ℝ)^(0.80 : ℝ) := ceil_rpow_le_twice hn (by norm_num)
  have hUf : (U.card : ℝ)*f = (n : ℝ)^(0.90 : ℝ)/2 := by
    rw [hc]; dsimp only [f]; rw [← mul_div_assoc, mul_comm (n : ℝ), ← Real.rpow_add_one hn'.ne']
    norm_num
  have hd (p : V × V) (hp : p ∈ T) : U.card * f + m ≤ ((N p).card : ℝ) := by
    rw [hUf]
    linarith only [hm, hgap, (Finset.mem_filter.mp hp).2]
  obtain ⟨R, hR, hlen, hhit⟩ := exists_multihit_set U T N hU hf0 hf1
    (fun _ _ => Finset.inter_subset_left.trans (Finset.filter_subset ..)) m k hd hk
  refine ⟨R, hR, ?_, ?_⟩
  · calc
      _ ≤ (m : ℝ)*(k : ℝ) := by exact_mod_cast hlen
      _ ≤ (2*(n : ℝ)^(0.80 : ℝ)) * (n : ℝ)^(0.15 : ℝ) :=
        mul_le_mul hm (Nat.floor_le (Real.rpow_nonneg hn'.le _)) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; norm_num
  · intro x hx y hy hgood
    have hp : (x,y) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hgood⟩
    rw [commonNb_restrict hR]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hhit (x,y) hp)

end EG.Classes
