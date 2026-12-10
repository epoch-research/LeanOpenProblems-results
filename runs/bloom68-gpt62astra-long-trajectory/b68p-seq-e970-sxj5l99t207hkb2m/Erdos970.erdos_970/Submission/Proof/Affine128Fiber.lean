import Submission.Proof.Affine128Axis
import Submission.Proof.Affine128Tail

/-! # The two signed fibers of one multiplier, in the original row interval -/
namespace Erdos970.Research.Affine128
open Finset Real Filter
open scoped Classical
noncomputable section

structure Reading (E : Finset ℕ) (S : Finset ℤ) (b : ℕ) : Prop where
  head : ∀ q∈E,q.Prime ∧ ¬q∣b
  avoid : ∀ i∈S,∀ q∈E, ¬q∣i.natAbs
  den : ∀ i∈S,i.natAbs.Coprime (rad b)

private theorem read_prime {E : Finset ℕ} {S : Finset ℤ} {b m s : ℕ} {c k i : ℤ}
    (read : Reading E S b) (hi : i∈S) (eqn : k*s=valAt b c i) (unit : IsUnit (k:ZMod (modulus b))) :
    ∀ l u : ℝ, s∈primes l u → s∈lastPrimes l u E m b c k unit := by
  intro l u hs
  have eqmod (q : ℕ) : (k:ZMod q)*s=(b:ZMod q)*i+c := by simpa [valAt] using congrArg (fun v : ℤ => (v:ZMod q)) eqn
  apply mem_filter.mpr; constructor
  · apply mem_filter.mpr; refine ⟨hs,(mem_pulled unit _).mpr ?_⟩; rw [eqmod]; exact denClass_of_index c i (read.den i hi)
  · intro q hq hit; obtain ⟨inE,_⟩ := mem_filter.mp hq
    let _ : Fact q.Prime := ⟨(read.head q inE).1⟩
    change (k:ZMod q)*s=c at hit
    have prod : (b:ZMod q)*i=0 := by linear_combination hit-eqmod q
    have bn : (b:ZMod q)≠0 := fun hz => (read.head q inE).2 ((ZMod.natCast_eq_zero_iff ..).mp hz)
    exact read.avoid i hi q inE (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((mul_eq_zero.mp prod).resolve_left bn)))

/-- Statement (14) after summing the two signs. Both absolute errors are
paid. The two *main terms* use only one width, even if the row crosses zero. -/
theorem two_signs {E : Finset ℕ} {S : Finset ℤ} {b m d D : ℕ} {c : ℤ} {Z X N L ε lo hi : ℝ}
    (read : Reading E S b) (cp : d.Coprime b) (bp : 0<b) (dp : 0<d) (ep : 0≤ε)
    (low : N^(1/5:ℝ)≤Z) (z1 : 1<Z) (xp : 0≤X) (high : X≤N^2) (lp : 0<L) (ord : lo≤hi)
    (cap : ∀ k : ℤ, k.natAbs=d → ∀ h : IsUnit (k:ZMod (modulus b)), LastCap N L ε D E m b c k h)
    (f : ℤ → ℕ) (data : ∀ i∈S, (f i).Prime ∧ Z≤f i ∧ (f i:ℝ)≤X ∧
      d*f i=(valAt b c i).natAbs ∧ lo≤(valAt b c i:ℝ) ∧ (valAt b c i:ℝ)≤hi) :
    (S.card:ℝ) ≤ (1+ε)*V E m/b*((hi-lo)/d/log Z)+2*X/L^D := by
  let A := S.filter fun i => 0≤valAt b c i
  let B := S.filter fun i => ¬0≤valAt b c i
  have count : (A.card:ℝ)+B.card=S.card := by exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun i => 0≤valAt b c i)
  have vn := V_nonneg (fun q h => (read.head q h).1) m
  have subread {T : Finset ℤ} (h : T⊆S) : Reading E T b := ⟨read.head,fun i ht => read.avoid i (h ht),fun i ht => read.den i (h ht)⟩
  have up := (ZMod.isUnit_iff_coprime ..).mpr (coprime_modulus cp); have um := up.neg
  have pu : IsUnit ((d:ℤ):ZMod (modulus b)) := by simpa using up
  have pcap := axis_bound (S:=A) (A:=max lo 0) (B:=max hi 0) (d:=d) (k:=(d:ℤ)) pu
    (cap _ rfl _) z1 low high xp lp ep vn (max_le_max ord le_rfl) dp bp f (fun i h => by
      obtain ⟨hs,sign⟩ := mem_filter.mp h; obtain ⟨pr,zs,xf,de,l,r⟩ := data i hs
      have eqn : (d:ℤ)*f i=valAt b c i := by exact (by exact_mod_cast de : (d:ℤ)*f i=((valAt b c i).natAbs:ℤ)).trans ((Int.natCast_natAbs _).trans (abs_of_nonneg sign))
      have eqr : (d:ℝ)*f i=(valAt b c i:ℝ) := by exact_mod_cast eqn
      refine ⟨pr,zs,xf,?_,?_,eqn,read_prime (subread (filter_subset ..)) h eqn _⟩
      · rw [eqr]; exact max_le l (by exact_mod_cast sign)
      · rw [eqr]; exact r.trans (le_max_left ..))
  have neu : IsUnit (Int.cast (R:=ZMod (modulus b)) (-(d:ℤ))) := by simpa using um
  have mcap := axis_bound (S:=B) (A:=max (-hi) 0) (B:=max (-lo) 0) (d:=d) (k:= -(d:ℤ)) neu (cap (-(d:ℤ)) (by simp) _) z1 low high xp lp ep vn
    (max_le_max (neg_le_neg ord) le_rfl) dp bp f (fun i h => by
      obtain ⟨hs,sign⟩ := mem_filter.mp h; obtain ⟨pr,zs,xf,de,l,r⟩ := data i hs
      have eqn : (-(d:ℤ))*f i=valAt b c i := by
        have hz := (by exact_mod_cast de : (d:ℤ)*f i=((valAt b c i).natAbs:ℤ)).trans ((Int.natCast_natAbs _).trans (abs_of_neg (lt_of_not_ge sign)))
        linarith only [hz]
      have eqr : (d:ℝ)*f i= -(valAt b c i:ℝ) := by exact_mod_cast (by linarith only [eqn] : (d:ℤ)*f i= -valAt b c i)
      refine ⟨pr,zs,xf,?_,?_,eqn,read_prime (subread (filter_subset ..)) h eqn _⟩
      · rw [eqr]; exact max_le (neg_le_neg r) (by exact_mod_cast neg_nonneg.mpr (lt_of_not_ge sign).le)
      · rw [eqr]; exact (neg_le_neg l).trans (le_max_left ..))
  have eqw : (max hi 0-max lo 0)+(max (-lo) 0-max (-hi) 0)=hi-lo := by grind
  rw [← count]; apply (add_le_add pcap mcap).trans_eq
  linear_combination (1+ε)*V E m/b/(d:ℝ)/log Z*eqw

end
end Erdos970.Research.Affine128
