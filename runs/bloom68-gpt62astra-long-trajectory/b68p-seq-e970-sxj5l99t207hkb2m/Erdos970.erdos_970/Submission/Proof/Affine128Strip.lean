import Submission.Proof.Affine128Physical
import Submission.Proof.Affine128Tail
import Submission.Proof.Affine128Scales

/-! # Division by the full head on the actual signed indices. -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Owners128 Coherent128 Supply126 LinePack125 Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

def head (Y : ℝ) (b : ℕ) (c : ℤ) := (Nat.primesLE ⌊Y⌋₊).filter (fun q : ℕ => ¬q∣b ∧ ¬q∣c.natAbs)
def misses (a : ℤ) (f : ℚ) (Y z : ℝ) := ((interval Y z).filter (fun q => ¬ Matches f q (-(a:ZMod q)))).filter (fun q => ¬q∣f.den)

theorem head_spec {Y : ℝ} {b q : ℕ} {c : ℤ} (yp : 0≤Y) : q∈head Y b c ↔ q.Prime ∧ (q:ℝ)≤Y ∧ ¬q∣b ∧ ¬q∣c.natAbs := by
  simp only [head,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff yp]; tauto

theorem misses_mass (a : ℤ) (f : ℚ) (Y z : ℝ) : recip (misses a f Y z) ≤ mismatch a f Y z := recip_mono (filter_subset ..)

theorem supported {x n p q : ℕ} {a i : ℤ} {f : ℚ} (full : Nat.primesLE x⊆n.primeFactors) (hit : Matches f p (-(a:ZMod p)))
    (pr : q.Prime) (hq : q≤x) (ne : q≠p) (ii : i∈indices x n a p) (dv : q∣(valAt f.den (intercept a f p) i).natAbs) :
    ¬q∣f.den ∧ ¬q∣(intercept a f p).natAbs := by
  let c := intercept a f p; have hd := Int.natCast_dvd.mpr dv
  have ib := index_free ii full pr hq ne
  have cp := intercept_coprime hit
  change (q:ℤ)∣(f.den:ℤ)*i+c at hd
  constructor
  · intro db; have dc := (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr db) i)).mp hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pr,Int.natCast_dvd.mp dc,db⟩) cp
  · intro dc; have d := Int.natCast_dvd.mp ((dvd_add_left (Int.natCast_dvd.mpr dc)).mp hd)
    rw [Int.natAbs_mul,Int.natAbs_natCast,pr.dvd_mul] at d
    rcases d with db|di
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pr,dc,db⟩) cp
    · exact ib di

/-- After discarding the designated progressions a prime of the remainder
must actually exceed z, not merely lie outside the chosen small-head bank. -/
theorem stripped_rough {x n p : ℕ} {a i : ℤ} {f : ℚ} {Y z : ℝ} (yp : 0≤Y) (zp : 0≤z)
    (full : Nat.primesLE x⊆n.primeFactors) (hit : Matches f p (-(a:ZMod p))) (hp : p.Prime)
    (cut : z≤(x:ℝ)) (owner : z<(p:ℝ)) (ii : i∈indices x n a p) :
    let c := intercept a f p; let v := (valAt f.den c i).natAbs; let E := head Y f.den c
    v≠0 → (∀ q∈misses a f Y z, ¬q∣v) → ∀ q : ℕ, q.Prime → q∣roughPart E v → z<(q:ℝ) := by
  intro c v E vn clean q pr d; by_contra! lo
  have sub : roughPart E v ∣ v := ⟨smallPart E v,by rw [mul_comm,split_parts E vn]⟩
  have dv := d.trans sub; have ne : q≠p := (Nat.cast_lt.mp (lo.trans_lt owner)).ne
  obtain ⟨db,dc⟩ := supported full hit pr (Nat.cast_le.mp (lo.trans cut)) ne ii dv
  by_cases y : (q:ℝ)≤Y
  · exact rough_free pr d ((head_spec yp).mpr ⟨pr,y,db,dc⟩)
  · exact clean q (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_interval zp).mpr ⟨pr,(lt_of_not_ge y).le,lo⟩,fun h => dc ((match_iff_intercept hp pr ne hit).mp h)⟩,db⟩) dv

/-- Direct cardinal bound for all small values, of both signs, on the full row. -/
theorem small_values {S : Finset ℤ} {b : ℕ} (bp : 0<b) (c : ℤ) {V : ℝ} (vp : 0≤V) :
    ((S.filter fun i => ((valAt b c i).natAbs:ℝ)≤V).card:ℝ) ≤ 2*V+1 := by
  let F := S.filter fun i => ((valAt b c i).natAbs:ℝ)≤V
  have sub : F.image (valAt b c)⊆Icc (-(⌊V⌋₊:ℤ)) (⌊V⌋₊:ℤ) := by
    intro n h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; have d := Nat.le_floor (mem_filter.mp hi).2
    have dint : |valAt b c i|≤ (⌊V⌋₊:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast d
    exact mem_Icc.mpr (abs_le.mp dint)
  have h := card_le_card sub; rw [card_image_of_injective _ (val_injective bp c),Int.card_Icc] at h
  have eqn : ((⌊V⌋₊:ℤ)+1- -(⌊V⌋₊:ℤ)).toNat=2*⌊V⌋₊+1 := by omega
  rw [eqn] at h; have h' : (F.card:ℝ)≤2*(⌊V⌋₊:ℝ)+1 := by exact_mod_cast h
  linarith only [h',Nat.floor_le vp]

end
end Erdos970.Research.Affine128
