import Submission.TwoPathLocal
import Submission.TwoPathPrune

/-! # A single incidence board for all restrictions of the local end pool

Choose exactly `M` middles at each ordered local pair. If `w(x,z)` counts
the selected triples with these two entries, put `r(z) = |U ∩ N_H(z)|`.
Then `w(x,z) ≤ r(z)` and `∑ r ≤ D²`. Adding `M*r(z)` to the column budget
costs at most `M*D²` in all and bounds *every* reverse transition by `1/M`.
-/
namespace E571.TwoPath.Pool
open Finset SimpleGraph
noncomputable section
variable {n M D : ℕ} {H : Host n} {s : Bool} {a : ℝ}

open scoped Classical in
/-- Any linear-sized restriction `X` of the ends supplies a core in the
*same* board. Its cell on the auxiliary side uses actual host neighbours. -/
lemma incidence (U : Pool H s M D a) (hM : 0 < M) (hMD : M ≤ D)
    (degree : ∀ z, H.G.degree z ≤ D) :
    ∃ P : Board H.G (1 / (M:ℝ)), ∀ X ⊆ U.U, ∀ ρ : ℝ, 0 ≤ ρ → 6*ρ*D ≤ a*#X →
      ∃ C : Core P ρ, C.cell true ⊆ X ∧ ∀ z ∈ C.cell false, H.side z = !s := by
  classical
  let V := Fin n
  have kit_exists (x y : V) : ∃ k ⊆ middles H x y, y ∈ U.N x → #k = M := by
    by_cases h : y ∈ U.N x
    · obtain ⟨k,hk,hc⟩ := exists_subset_card_eq (U.ample x y h); exact ⟨k,hk,fun _ => hc⟩
    · exact ⟨∅,empty_subset _,fun hy => (h hy).elim⟩
  choose kit hkit kit_size using kit_exists
  let w (x z : V) : ℝ := #((U.N x).filter fun y => z ∈ kit x y)
  let r (z : V) : ℝ := #(U.U.filter fun y => H.G.Adj y z)
  let P (x : V) : ℝ := if x ∈ U.U then (M:ℝ)*D else 0
  let Q (z : V) : ℝ := (∑ x, w x z) + M*r z
  let T : ℝ := 2*M*D^2
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hd : 0 < (D:ℝ) := by exact_mod_cast hM.trans_le hMD
  have hmd : (M:ℝ) ≤ D := by exact_mod_cast hMD
  have hT : 0 < T := by dsimp [T]; positivity
  have hU : (#U.U:ℝ) ≤ D := by exact_mod_cast U.size
  have nr (x : V) : (#(U.N x) : ℝ) ≤ D := by exact_mod_cast (card_le_card (U.sub x)).trans U.size
  have w0 (x z : V) : 0 ≤ w x z := by dsimp [w]; positivity
  have r0 (z : V) : 0 ≤ r z := by dsimp [r]; positivity
  have rout (x z : V) (hx : x ∉ U.U) : w x z = 0 := by simp [w,U.out x hx]
  have rsize (z : V) : r z ≤ D := by dsimp [r]; exact_mod_cast (card_filter_le ..).trans U.size
  have wsize (x z : V) : w x z ≤ D := (Nat.cast_le.mpr (card_filter_le ..)).trans (nr x)
  have wr (x z : V) : w x z ≤ r z := by
    apply Nat.cast_le.mpr; apply card_le_card
    intro y hy; obtain ⟨hxy,hz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨U.sub x hxy,((mem_middles H).mp (hkit x y hz)).2⟩
  have row (x : V) : ∑ z, w x z = M * (#(U.N x) : ℝ) := by
    simp only [w,natCast_card_filter]; rw [sum_comm]
    calc
      _ = ∑ _y ∈ U.N x, (M:ℝ) := sum_congr rfl fun y hy => by simp [kit_size x y hy]
      _ = _ := by simp [mul_comm]
  have row_le (x : V) : ∑ z, w x z ≤ P x := by
    rw [row]; by_cases hx : x ∈ U.U
    · simpa only [P,if_pos hx] using mul_le_mul_of_nonneg_left (nr x) hm.le
    · simp [P,hx,U.out x hx]
  have ptotal : ∑ x, P x ≤ (M:ℝ)*D^2 := by
    simp only [P,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hU (mul_nonneg hm.le hd.le)]
  have col_le (z : V) : ∑ x, w x z ≤ (D:ℝ)^2 := by
    rw [← sum_subset (subset_univ U.U) (fun x _ hx => rout x z hx)]
    have h := sum_le_sum (s := U.U) (fun x _ => wsize x z)
    simp only [sum_const,nsmul_eq_mul] at h; nlinarith only [h,mul_le_mul_of_nonneg_right hU hd.le]
  have rtotal : ∑ z, r z ≤ (D:ℝ)^2 := by
    simp only [r,natCast_card_filter]; rw [sum_comm]
    have h (y : V) : (∑ z : V, if H.G.Adj y z then (1:ℝ) else 0) ≤ D := by
      rw [sum_boole,← H.G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]; exact_mod_cast degree y
    have hh := sum_le_sum (s := U.U) (fun y _ => h y)
    simp only [sum_const,nsmul_eq_mul] at hh; nlinarith only [hh,mul_le_mul_of_nonneg_right hU hd.le]
  have total : ∑ z, Q z ≤ T := by
    simp only [Q,sum_add_distrib,← mul_sum]; rw [sum_comm]
    have ht := (sum_le_sum (s := univ) fun x _ => row_le x).trans ptotal
    dsimp only [T]; nlinarith only [ht,mul_le_mul_of_nonneg_left rtotal hm.le]
  have hq (z : V) : Q z ≤ 2*(D:ℝ)^2 := by
    dsimp only [Q]; nlinarith only [col_le z, mul_le_mul hmd (rsize z) (r0 z) hd.le]
  have hadd (x z : V) : (M:ℝ)*w x z ≤ Q z := by
    dsimp [Q]; linarith only [mul_le_mul_of_nonneg_left (wr x z) hm.le, sum_nonneg (s := univ) (fun y _ => w0 y z)]
  let t : Table H.G (1 / (M:ℝ)) := {
    w := fun x z => w x z / T, p := fun x => P x / T, q := fun z => Q z / T
    w0 := fun x z => div_nonneg (w0 x z) hT.le
    row := fun x => by rw [← sum_div]; gcongr; exact row_le x
    col := fun z => by rw [← sum_div]; gcongr; exact le_add_of_nonneg_right (mul_nonneg hm.le (r0 z))
    psum := by rw [← sum_div,div_le_one hT]; dsimp [T]; linarith only [ptotal,show 0 ≤ (M:ℝ)*D^2 by positivity]
    qsum := by rwa [← sum_div,div_le_one hT]
    psmall := fun x => by
      rw [div_le_div_iff₀ hT hm]; dsimp [T,P]; split_ifs
      · nlinarith only [mul_le_mul_of_nonneg_right hmd (mul_nonneg hm.le hd.le),show 0 ≤ (M:ℝ)*D^2 by positivity]
      · simp only [zero_mul,one_mul]; positivity
    qsmall := fun z => by rw [div_le_div_iff₀ hT hm]; dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_right (hq z) hm.le]
    wrow := fun x z => by
      rw [← mul_div_assoc,(div_le_div_iff_of_pos_right hT),one_div,← div_eq_inv_mul, le_div_iff₀ hm]
      by_cases hx : x ∈ U.U
      · simpa [P,hx,mul_comm] using mul_le_mul_of_nonneg_right (wsize x z) hm.le
      · simp [P,hx,rout x z hx]
    wcol := fun x z => by
      rw [← mul_div_assoc,(div_le_div_iff_of_pos_right hT),one_div,← div_eq_inv_mul, le_div_iff₀ hm,mul_comm]
      exact hadd x z
    adj := by
      intro x z h
      have hw := pos_of_mul_pos_left (show 0 < w x z * T⁻¹ by simpa [div_eq_mul_inv] using h) (inv_nonneg.mpr hT.le)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #((U.N x).filter fun y => z ∈ kit x y) by dsimp [w] at hw; exact_mod_cast hw)
      exact ((mem_middles H).mp (hkit x y (mem_filter.mp hy).2)).1
  }
  let Z := univ.filter fun z => 0 < r z
  have he : 0 ≤ 1/(M:ℝ) := by positivity
  refine ⟨t.board he, fun X hX ρ hρ hsize => ?_⟩
  obtain ⟨C,hCX,hCZ⟩ := t.core he X Z hρ (fun x hx => by change 0 < P x / T; simp [P,hX hx]; positivity)
    (fun z hz => by
      change 0 < Q z / T; apply div_pos _ hT
      exact add_pos_of_nonneg_of_pos (sum_nonneg fun x _ => w0 x z) (mul_pos hm (mem_filter.mp hz).2)) (by
      change 3*ρ ≤ ∑ x ∈ X, ∑ z ∈ Z, w x z / T
      simp_rw [← sum_div]; rw [le_div_iff₀ hT]
      have eqn (x : V) : ∑ z ∈ Z, w x z = M * (#(U.N x):ℝ) := by
        rw [← row]; apply sum_subset (subset_univ _); intro z _ hz
        have hh : r z ≤ 0 := le_of_not_gt (fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact le_antisymm ((wr x z).trans hh) (w0 x z)
      simp_rw [eqn]
      have h := sum_le_sum (s := X) fun x hx => mul_le_mul_of_nonneg_left (U.many x (hX hx)) hm.le
      simp only [sum_const,nsmul_eq_mul] at h
      dsimp only [T]; nlinarith only [h,mul_le_mul_of_nonneg_right hsize (mul_nonneg hm.le hd.le)])
  refine ⟨C,hCX, fun z hz => ?_⟩
  have hr := (mem_filter.mp (hCZ hz)).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(U.U.filter fun y => H.G.Adj y z) by dsimp [r] at hr; exact_mod_cast hr)
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  have hside := H.apart ha; rw [U.side x hx] at hside
  exact (show ∀ u v : Bool, u ≠ v → v = !u by decide) _ _ hside

end
end E571.TwoPath.Pool
