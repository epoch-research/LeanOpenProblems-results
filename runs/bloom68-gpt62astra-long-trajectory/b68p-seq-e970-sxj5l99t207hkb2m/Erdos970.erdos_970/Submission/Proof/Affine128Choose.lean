import Submission.Proof.Affine128Strip

/-! # Canonical-data existence on the kept part of the original affine row -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Coherent128 Supply126 LinePack125 Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

theorem choose_factors {x n p : ℕ} {a i : ℤ} {f : ℚ} {Y z U X : ℝ} (yp : 0≤Y) (zp : 0<z)
    (full : Nat.primesLE x⊆n.primeFactors) (hit : Matches f p (-(a:ZMod p))) (hp : p.Prime)
    (cut : z≤(x:ℝ)) (owner : z<(p:ℝ)) (ii : i∈indices x n a p) (big : 1<area x)
    (ue : U=(area x)^(1/200:ℝ)) (ze : z=(area x)^(24/100:ℝ)) (cube : X<z^3) (top : X≤((area x)^(266/1000:ℝ))^2) :
    let c := intercept a f p; let v := (valAt f.den c i).natAbs; let E := head Y f.den c
    let m := smallPart E v
    (area x)^(505/1000:ℝ)<(v:ℝ) → (v:ℝ)≤X → (m:ℝ)≤U → (∀ q∈misses a f Y z, ¬q∣v) →
    ∃ t s : ℕ, (t=1 ∨ t∈band (area x) (24/100) (266/1000)) ∧ s.Prime ∧
      (if t=1 then (area x)^(1/2:ℝ) else z) ≤ s ∧ (m*t)*s=v := by
  intro c v E m large xmax mu clean
  let N := area x; have np := zero_lt_one.trans big
  have vp : 0<v := Nat.cast_pos.mp ((rpow_pos_of_pos np _).trans large)
  let u := roughPart E v; have eqn : m*u=v := split_parts E vp.ne'
  have realEq : (m:ℝ)*(u:ℝ)=(v:ℝ) := by exact_mod_cast eqn
  have um : U * N^(1/2:ℝ)=N^(505/1000:ℝ) := by change U*(area x)^(1/2:ℝ) = _; rw [ue,←rpow_add np]; norm_num [N]
  have su : N^(1/2:ℝ)<(u:ℝ) := by
    by_contra! h; exact large.not_ge (realEq.symm.le.trans ((mul_le_mul mu h (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans mu)).trans_eq um))
  have u1 : 1<u := Nat.one_lt_cast.mp ((one_le_rpow big.le (by norm_num : 0≤(1/2:ℝ))).trans_lt su)
  have uv : u≤v := Nat.le_of_dvd (by omega) ⟨m,eqn.symm.trans (mul_comm ..)⟩
  have rough := stripped_rough yp zp.le full hit hp cut owner ii vp.ne' clean
  rcases prime_or_semiprime u1 zp (((Nat.cast_le.mpr uv).trans xmax).trans_lt cube) rough with prime|⟨t,s,ht,hs,zt,ts,eq⟩
  · exact ⟨1,u,Or.inl rfl,prime,by rw [if_pos rfl]; exact su.le,by simpa using eqn⟩
  · have sq : (t:ℝ)^2 ≤ (u:ℝ) := by exact_mod_cast (show t^2 ≤ u by rw [sq,eq]; exact Nat.mul_le_mul_left t ts)
    have pt : (t:ℝ)≤N^(266/1000:ℝ) := by nlinarith only [sq,(Nat.cast_le.mpr uv : (u:ℝ)≤v),xmax,top,rpow_pos_of_pos np (266/1000)]
    refine ⟨t,s,Or.inr (mem_band.mpr ⟨ht,ze ▸ zt,pt⟩),hs,?_,?_⟩
    · simpa [ht.ne_one] using (zt.le.trans (Nat.cast_le.mpr ts))
    · rw [eq] at eqn; simpa [mul_assoc] using eqn

end
end Erdos970.Research.Affine128
