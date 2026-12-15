import Submission.Mix
import Submission.Det
import Submission.Local

/-! Diagonal and positive-shift decompositions of the two dispersion energies. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

private lemma sum_pair_comm (I J : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ I, ∑ n ∈ J, ∑ k ∈ J, F i n k) = ∑ n ∈ J, ∑ k ∈ J, ∑ i ∈ I, F i n k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma sum_symmetric (I : Finset ℕ) (F : ℕ → ℕ → ℝ) (hs : ∀ n k, F n k = F k n) :
    (∑ n ∈ I, ∑ k ∈ I, F n k) =
      (∑ n ∈ I, F n n) + 2 * ∑ n ∈ I, ∑ k ∈ I, if k < n then F n k else 0 := by
  have hd : (∑ n ∈ I, F n n) = ∑ n ∈ I, ∑ k ∈ I, if n = k then F n k else 0 := by
    refine sum_congr rfl fun n hn => ?_
    rw [sum_ite_eq, if_pos hn]
  rw [hd, two_mul]
  conv_rhs => rhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy n k with h | rfl | h
  · simp [h, h.ne, h.not_gt, hs k n]
  · simp
  · simp [h, h.ne', h.not_gt]

/-- A positive difference in the pool is less than `N = R*H`, while `r ≥ R`. -/
private lemma shift_index (s : a.Span N M R H c) {r n k : ℕ}
    (hr : r ∈ dy R) (hn : n ∈ a.pool N) (hk : k ∈ a.pool N)
    (hlt : k < n) (hmod : n ≡ k [MOD r]) : ∃ h ∈ Icc 1 H, n = k+h*r := by
  obtain ⟨h, he⟩ := (Nat.modEq_iff_exists_eq_add hlt.le).mp hmod.symm
  have hu := (mem_Ico.mp (a.pool_dy N hn)).2
  have hl := (mem_Ico.mp (a.pool_dy N hk)).1
  have hp : 0 < h := Nat.pos_of_mul_pos_left (show 0 < r*h by omega)
  have hb : h ≤ H := by
    apply (Nat.mul_le_mul_left_iff s.rp).mp
    rw [← s.nr]
    exact (Nat.mul_le_mul_right h (mem_Ico.mp hr).1).trans (by omega)
  rw [mul_comm r h] at he
  exact ⟨h, mem_Icc.mpr ⟨hp, hb⟩, he⟩

private lemma sum_by_shift (s : a.Span N M R H c) {r n k : ℕ}
    (hr : r ∈ dy R) (hn : n ∈ a.pool N) (hk : k ∈ a.pool N) (x : ℝ) (g : ℕ → ℝ)
    (hz : ¬ n ≡ k [MOD r] → x = 0) (he : ∀ h ∈ Icc 1 H, n = k+h*r → x = g h) :
    (if k < n then x else 0) = ∑ h ∈ Icc 1 H, if n = k+h*r then g h else 0 := by
  have hp : 0 < r := s.rp.trans (mem_Ico.mp hr).1
  by_cases hi : ∃ h ∈ Icc 1 H, n = k+h*r
  · obtain ⟨h, hh, e⟩ := hi
    have hlt : k < n := by
      rw [e]
      exact lt_add_of_pos_right _ (Nat.mul_pos (mem_Icc.mp hh).1 hp)
    rw [if_pos hlt, sum_eq_single_of_mem h hh, if_pos e, he h hh e]
    intro t _ ht
    exact if_neg fun et => ht (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel (et.symm.trans e)))
  · rw [sum_eq_zero]
    · split
      · rename_i hlt
        exact hz fun hm => hi (shift_index s hr hn hk hlt hm)
      · rfl
    · exact fun h hh => if_neg fun e => hi ⟨h, hh, e⟩

/-- Split a symmetric kernel supported on congruent pairs. On a positive shift
`n = k+h*r` its value is given by `G h n k`, so the sum of the weights is `tie`. -/
private lemma split_kernel (s : a.Span N M R H c) (F G : ℕ → ℕ → ℕ → ℝ)
    (hs : ∀ r n k, F r n k = F r k n)
    (hz : ∀ r ∈ dy R, ∀ n ∈ a.pool N, ∀ k ∈ a.pool N,
      ¬ n ≡ k [MOD r] → F r n k = 0)
    (he : ∀ r ∈ dy R, ∀ n ∈ a.pool N, ∀ k ∈ a.pool N, ∀ h ∈ Icc 1 H,
      n = k+h*r → F r n k = G h n k) :
    (∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, F r n k) =
      (∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, F r n n) +
        2 * ∑ h ∈ Icc 1 H, ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, tie R h n k * G h n k := by
  have hoff : (∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, ∑ k ∈ a.pool N,
      if k < n then F r n k else 0) =
      ∑ h ∈ Icc 1 H, ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, tie R h n k * G h n k := by
    simp only [mul_sum]
    rw [sum_pair_comm, sum_pair_comm (Icc 1 H)]
    refine sum_congr rfl fun n hn => sum_congr rfl fun k hk => ?_
    calc
      _ = ∑ r ∈ dy R, ∑ h ∈ Icc 1 H, (if n = k+h*r then (r:ℝ) else 0) * G h n k := by
        refine sum_congr rfl fun r hr => ?_
        rw [sum_by_shift s hr hn hk _ (fun h => G h n k) (hz r hr n hn k hk)
          (he r hr n hn k hk), mul_sum]
        simp only [mul_ite_zero, ite_zero_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun h hh => ?_
        rw [tie_sum R h n k (mem_Icc.mp hh).1, sum_mul]
  rw [← hoff, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_symmetric _ _ (hs r), mul_add, mul_left_comm (r:ℝ) 2]

/-- Both indices are inverses of `m` modulo `r`. -/
private lemma common_residue {r n k m : ℕ} (hn : 0 < n) (hk : 0 < k) (hm : 0 < m)
    (dn : r ∣ n*m-1) (dk : r ∣ k*m-1) : n ≡ k [MOD r] := by
  have en : 1 ≡ n*m [MOD r] := (Nat.modEq_iff_dvd' (Nat.mul_pos hn hm)).mpr dn
  have ek : 1 ≡ k*m [MOD r] := (Nat.modEq_iff_dvd' (Nat.mul_pos hk hm)).mpr dk
  calc
    n = n*1 := (mul_one _).symm
    _ ≡ n*(k*m) [MOD r] := ek.mul_left n
    _ = k*(n*m) := mul_left_comm _ _ _
    _ ≡ k*1 [MOD r] := en.symm.mul_left k
    _ = k := mul_one _

theorem ray_split (s : a.Span N M R H c) (α V : ℕ → ℝ) :
    energy R c (a.ray N α V) = a.diag N R c α V + 2 * a.off N R H c α V := by
  let w (r m n : ℕ) := if r ∣ n*m-1 then α n * V ((n*m-1)/r) else 0
  let F (r n k : ℕ) := ∑ m ∈ belt c r, w r m n * w r m k
  calc
    _ = ∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, F r n k := by
      unfold energy ray
      refine sum_congr rfl fun r _ => congrArg ((r:ℝ) * ·) ?_
      simp only [sq, sum_mul_sum]
      exact sum_pair_comm (belt c r) (a.pool N) (fun m n k => w r m n * w r m k)
    _ = (∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, F r n n) + 2 * a.off N R H c α V := by
      refine split_kernel s F (fun h n k => ∑ u ∈ Ico (c*n*k) (4*c*n*k), raw α V h n k u)
        ?_ ?_ ?_
      · exact fun _ _ _ => sum_congr rfl fun _ _ => mul_comm _ _
      · intro r hr n hn k hk hz
        refine sum_eq_zero fun m hm => ?_
        have hp : 0 < r := s.rp.trans (mem_Ico.mp hr).1
        have hm' : 0 < m := lt_trans (Nat.mul_pos s.cp hp) (mem_Ioc.mp hm).1
        simp only [w, ite_zero_mul_ite_zero]
        exact if_neg fun d => hz (common_residue (a.pool_rough hn).1 (a.pool_rough hk).1 hm'
          d.1 d.2)
      · intro r hr n _ k hk h hh e
        obtain ⟨hp, hu⟩ := mem_Icc.mp hh
        have hco : h.Coprime k := Nat.coprime_of_dvd fun p hpr hd =>
          (a.pool_rough hk).2 p hpr ((Nat.le_of_dvd hp hd).trans (hu.trans s.hg))
        have hd := determinant n k h r c (a.pool_rough hk).1 hp (s.rp.trans (mem_Ico.mp hr).1)
          s.cp e hco.symm V
        simp only [F, w, raw, rowTerm, ite_zero_mul_ite_zero]
        simpa only [sum_filter, mul_sum, mul_ite_zero, mul_mul_mul_comm (α n) (α k)] using
          congrArg (fun x : ℝ => α n * α k * x) hd
    _ = _ := by
      refine congrArg (· + 2 * a.off N R H c α V) ?_
      unfold diag
      refine sum_congr rfl fun r _ => congrArg ((r:ℝ) * ·) ?_
      unfold F
      rw [sum_comm]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      by_cases hd : r ∣ n*m-1 <;> simp [w, hd, sq]

theorem ref_split (s : a.Span N M R H c) (α : ℕ → ℝ) :
    2 * a.offRef N R H c α ≤ a.ref N R c α := by
  let F (r n k : ℕ) := if n ≡ k [MOD r] then α n * α k * (3*c:ℝ) else 0
  calc
    _ ≤ (∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, F r n n) + 2 * a.offRef N R H c α := by
      apply le_add_of_nonneg_left
      refine sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun n _ => ?_)
      dsimp only [F]
      rw [if_pos (Nat.ModEq.refl n)]
      exact mul_nonneg (mul_self_nonneg _) (by positivity)
    _ = ∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, F r n k := by
      symm
      refine split_kernel s F (fun _ n k => α n * α k * (3*c:ℝ)) ?_ ?_ ?_
      · intro r n k
        simp only [F, Nat.ModEq.comm, mul_comm]
      · exact fun _ _ _ _ _ _ hz => if_neg hz
      · intro r _ n _ k _ h _ e
        apply if_pos
        rw [e, Nat.add_mul_modulus_modEq_iff]
    _ = _ := by
      rw [ref, mul_comm (3 * (c:ℝ)), sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_assoc]
      simp only [F, sum_mul, ite_zero_mul]

end E821.Frame
