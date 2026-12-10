import Submission.Proof.Affine128Strip
import Submission.Proof.Affine128Budget

/-! # Deletion and preparation of the actual original row -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Coherent128 Supply126 Owners128 LinePack125 Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

def kept (S : Finset ℤ) (E F : Finset ℕ) (b : ℕ) (c : ℤ) (V U : ℝ) := S.filter fun i =>
  let v := (valAt b c i).natAbs; ¬(v:ℝ)≤V ∧ ¬U<(smallPart E v:ℝ) ∧ ¬∃ q∈F,q∣v

theorem kept_bill (S : Finset ℤ) (E F : Finset ℕ) (b : ℕ) (c : ℤ) (V U : ℝ) :
    (S.card:ℝ) ≤ (kept S E F b c V U).card +
      (S.filter fun i => ((valAt b c i).natAbs:ℝ)≤V).card +
      (S.filter fun i => U<(smallPart E (valAt b c i).natAbs:ℝ)).card +
      (S.filter fun i => ∃ q∈F,q∣(valAt b c i).natAbs).card := by
  let v (i) := (valAt b c i).natAbs
  let B := S.filter fun i => (v i:ℝ)≤V
  let M := S.filter fun i => U<(smallPart E (v i):ℝ)
  let D := S.filter fun i => ∃ q∈F,q∣v i
  let G := kept S E F b c V U
  have sub : S⊆G∪B∪M∪D := by intro i hi; simp only [G,kept,B,M,D,v,mem_union,mem_filter,hi,true_and]; tauto
  have bd := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le G B) _)) _))
  exact_mod_cast bd

/-- Defect bill with fixed absolute coefficient. We take X=N^.02 and sieve
with all primes through floor(sqrt X); the label may be one of these primes. -/
theorem defect_bill {x n p : ℕ} {a : ℤ} {f : ℚ} {Y : ℝ} {K : ℝ} {J : ℕ}
    (full : Nat.primesLE x⊆n.primeFactors) (pr : p.Prime) (plo : (area x)^(47/100:ℝ)≤p)
    (ht : Room (area x) p (area x/p) (logs x) ((area x)^u₀) ((area x)^(1/200:ℝ)) ((area x/p)*((logs x)^J)^2) J K)
    (ms : mismatch a f Y ((area x)^u₀)≤tolerance) (c : ℤ) :
    let N := area x; let H := N/p; let L := log N; let F := misses a f Y (N^u₀)
    (((indices x n a p).filter fun i => ∃ q∈F,q∣(valAt f.den c i).natAbs).card:ℝ) ≤
      (8*H/(L/50))*tolerance+520*H/(L/50)^2 := by
  intro N H L F
  let S := indices x n a p; let X := N^(1/50:ℝ); let Q := ⌊sqrt X⌋₊; let m := ⌈H⌉₊; let l := lo a p
  have big := ht.big; have np := zero_lt_one.trans big; have lp := log_pos big
  have hp := (rpow_pos_of_pos np _).trans_le ht.Hlow
  have H1 := (one_le_rpow big.le (by norm_num : 0≤(52/100:ℝ))).trans ht.Hlow
  have inside : S⊆Ico l (l+m) := by
    have diam : hi x a p-l < (m:ℤ) := by exact_mod_cast (span_lt (x:=x) a pr.pos).trans_le (show (x:ℝ)^2/p ≤ m by simpa [H,N,m,l] using Nat.le_ceil H)
    intro i h; obtain ⟨lower,up⟩ := mem_Icc.mp (indices_subset pr.pos h); exact mem_Ico.mpr ⟨lower,by omega⟩
  have sq : sqrt N=(x:ℝ) := by simp [N,sqrt_sq]
  have qcap : (Q:ℝ) ≤ N^(1/100:ℝ) := by
    apply (Nat.floor_le (sqrt_nonneg _)).trans; rw [sqrt_eq_rpow]; dsimp only [X]; rw [←rpow_mul np.le]; norm_num [N]
  have avoid (i) (ii : i∈S) (q) (hq : q∈Nat.primesLE Q) : ¬(q:ℤ)∣i := by
    have qr : (q:ℝ)≤N^(1/100:ℝ) := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq)).trans qcap
    have qx : q≤x := Nat.cast_le.mp (qr.trans ((rpow_le_rpow_of_exponent_le big.le (by norm_num : (1/100:ℝ)≤1/2)).trans_eq ((sqrt_eq_rpow (x:=N)).symm.trans sq)))
    have ne := Nat.cast_lt.mp (qr.trans_lt ((rpow_lt_rpow_of_exponent_lt big (by norm_num : (1/100:ℝ)<47/100)).trans_le plo))
    exact fun dvd => index_free ii full (Nat.prime_of_mem_primesLE hq) qx ne.ne (Int.natCast_dvd.mp dvd)
  have xn : 1<X := one_lt_rpow big (by norm_num)
  have lg : log X=L/50 := by rw [log_rpow np]; ring
  have fs (q) (hq : q∈F) := (mem_interval (rpow_nonneg np.le u₀)).mp (mem_filter.mp (mem_filter.mp hq).1).1
  have fc : (F.card:ℝ) ≤ N^u₀ := by
    have sub : F⊆Icc 1 ⌊N^u₀⌋₊ := fun q hq => mem_Icc.mpr ⟨(fs q hq).1.one_le,Nat.le_floor (fs q hq).2.2⟩
    exact (Nat.cast_le.mpr ((card_le_card sub).trans_eq (by simp))).trans (Nat.floor_le (rpow_nonneg np.le _))
  have cost := defect_cap (b:=f.den) (c:=c) inside avoid (fun q hq => ⟨(fs q hq).1,((fs q hq).1.coprime_iff_not_dvd.mpr (mem_filter.mp hq).2).symm⟩) xn le_rfl (by rw [lg]; linarith only [ht.logs] : 1≤log X)
  have loss := (misses_mass a f Y (N^u₀)).trans ms
  have nb : (m:ℝ)≤2*H := (Nat.ceil_lt_add_one hp.le).le.trans (by linarith only [H1])
  rw [lg] at cost
  refine cost.trans (add_le_add ?_ ?_)
  · exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [nb]) (by positivity : 0≤L/50)) loss (sum_nonneg fun _ _ => by positivity) (by positivity)
  · calc
      _ = 520*(F.card*X)/(L/50)^2 := by ring
      _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_right fc (by dsimp [X]; positivity)).trans ht.trial

end
end Erdos970.Research.Affine128
