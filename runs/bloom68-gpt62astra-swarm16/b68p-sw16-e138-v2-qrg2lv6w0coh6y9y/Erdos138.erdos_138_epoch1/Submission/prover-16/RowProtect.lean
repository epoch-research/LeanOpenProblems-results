import Submission.RowCases
import Submission.LocalTransport

/-! Filter tests on radial lookup tables, pulled back to actual progression sites. -/

open Finset
namespace Erdos138.RowProtect
open RowCases Protection

/-- Layout using the integer radius and its reductions modulo row-dependent moduli. -/
abbrev layout {A Z : Type} {k H : ℕ} (ell : Z → ℕ) (lab : A → Fin k → Z)
    (rad : A → Fin k → Fin (H+1)) : Layout A Z k where
  HKey z := ZMod (ell z)
  JKey _ := Fin (H+1)
  lab := lab
  hk a t := (rad a t).val
  jk := rad

/-- The guarantee supplied by the weighted baseline coloring. -/
def Balanced {k : ℕ} {Z : Type} [DecidableEq Z] (f : Fin k → Z) (base : Z → Bool) (n0 : ℕ) : Prop :=
  let s := univ.image f
  let w (z : Z) := min (((univ.filter (f · = z)).card : ℕ) : ℝ) (n0:ℝ)
  (k:ℝ)/4 ≤ (∑ z ∈ s, w z) → ∀ b : Bool, (k:ℝ)/20 ≤ ∑ z ∈ s.filter (base · ≠ b), w z

/-- We may include unvisited labels in the weighted guarantee. -/
theorem balanced_of_univ {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {f : Fin k → Z}
    {base : Z → Bool} {n0 : ℕ} (h : let w (z : Z) := min (((univ.filter (f · = z)).card : ℕ):ℝ) (n0:ℝ)
      (k:ℝ)/4 ≤ (∑ z, w z) → ∀ b : Bool, (k:ℝ)/20 ≤ ∑ z ∈ univ.filter (base · ≠ b), w z) :
    Balanced f base n0 := by
  classical
  let w (z:Z) := min (((univ.filter (f · = z)).card : ℕ):ℝ) (n0:ℝ)
  have h0 (z : Z) (hz : z ∉ univ.image f) : w z = 0 := by
    have hne (i:Fin k) : f i ≠ z := fun hi => hz (hi ▸ Finset.mem_image_of_mem f (mem_univ i))
    simp [w, hne, Nat.cast_nonneg]
  intro hmass b
  change (k:ℝ)/20 ≤ ∑ z ∈ (univ.image f).filter (base · ≠ b), w z
  rw [Finset.sum_subset (s₂ := univ.filter (base · ≠ b))
    (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
    (fun z hz hn => h0 z (fun hi => hn (mem_filter.mpr ⟨hi,(mem_filter.mp hz).2⟩)))]
  apply h _ b
  exact hmass.trans_eq (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => h0 z hz))

section
variable {A Z : Type} [DecidableEq Z] {k H L M : ℕ} {ell : Z → ℕ}
    {lab : A → Fin k → Z} {rad : A → Fin k → Fin (H+1)}
local notation "X" => layout ell lab rad
local notation "R[" a "," z "]" => positions (layout ell lab rad) a z

private theorem lab_pos {a : A} {z : Z} (t : R[a,z]) : lab a t.val = z :=
  (mem_filter.mp t.property).2

/-- Row profile independent of the prime assignment. -/
def Profile (lab : A → Fin k → Z) (rad : A → Fin k → Fin (H+1)) (a : A) (z : Z) (E : ℕ) : Prop :=
  let s := RowRegime.fiber univ (lab a) z
  ∃ C B : ℤ, ∃ e : Fin s.card ≃ ↥s, ∀ j,
    ((rad a (e j).val).val : ℤ) = C+B*j.val+(E:ℤ)*(j.val:ℤ)^2

private theorem rad_mod {q E x n : ℕ} {C B : ℤ}
    (ht : (x:ℤ) = C + B*n + (E:ℤ)*(n:ℤ)^2) :
    (x:ZMod q) = LocalQuad.eval (C:ZMod q) (B:ZMod q) (E:ZMod q) (n:ZMod q) := by
  unfold LocalQuad.eval
  exact_mod_cast congrArg (fun r:ℤ => (r:ZMod q)) ht

omit [DecidableEq Z] in
private theorem keyH_eq {a : A} {t : Fin k} {z : Z} (e : lab a t=z) :
    (X).htag a t = ⟨z, ((rad a t).val : ZMod (ell z))⟩ := by subst z; rfl
omit [DecidableEq Z] in
private theorem keyJ_eq {a : A} {t : Fin k} {z : Z} (e : lab a t=z) :
    (X).jtag a t = ⟨z,rad a t⟩ := by subst z; rfl
omit [DecidableEq Z] in
private theorem at_h_eq {a : A} {t : Fin k} {z : Z} (hz : lab a t=z) (h : ∀ z,(X).HT L z) :
    Layout.bit (h ((X).lab a t) ((X).hk a t)) = LocalQuad.hit (h z) ((rad a t).val : ZMod (ell z)) := by
  subst z; rfl
omit [DecidableEq Z] in
private theorem at_col_eq {a : A} {t : Fin k} {z : Z} (hz : lab a t=z) (base : Z → Bool) (w : ∀ z,(X).Row L M z) :
    (X).col base w a t = xor (xor (base z) (LocalQuad.hit (w z).1 ((rad a t).val : ZMod (ell z)))) (LocalQuad.hit (w z).2 (rad a t)) := by
  subst z; rfl

/-- A nonexceptional prime allows both tagged key multiplicities to be bounded on this row. -/
theorem thin_on_profile {a : A} {z : Z} {E : ℕ} (hprof : Profile lab rad a z E)
    (he : 0<E) (hz : ¬ell z ∣ E) (hp : (ell z).Prime) (hk : k ≤ ell z) :
    Thin R[a,z] ((X).htag a) ∧ Thin R[a,z] ((X).jtag a) := by
  classical
  let s := R[a,z]
  have hs : s.card ≤ k := by simpa [s,positions,RowRegime.fiber] using Finset.card_filter_le (univ : Finset (Fin k)) (lab a · = z)
  have : Fact (ell z).Prime := ⟨hp⟩
  have hn : (E:ZMod (ell z)) ≠ 0 := (ZMod.natCast_eq_zero_iff E (ell z)).not.mpr hz
  obtain ⟨C,B,e,hQ⟩ := hprof
  have hl (t : Fin s.card) : lab a (e t).val = z := lab_pos (rad := rad) (ell := ell) (e t)
  constructor
  · intro ⟨z',y⟩
    by_cases hzz : z'=z
    · subst z'
      apply LocalQuad.row_fiber_le_two e (fun x:ℕ => (x:ZMod (ell z))) (LocalQuad.zmod_nat_injOn (hs.trans hk)) (C:ZMod (ell z)) (B:ZMod (ell z)) (E:ZMod (ell z)) y hn
      intro t ht
      rw [keyH_eq (hl t)] at ht
      exact (rad_mod (hQ t)).symm.trans (Sigma.mk.inj_iff.mp ht).2.eq
    · suffices hf : ∀ t ∈ s, (X).htag a t ≠ ⟨z',y⟩ by simp [s] at hf ⊢; aesop
      intro t ht htag
      have hm : lab a t = z := (mem_filter.mp ht).2
      have hm' : lab a t = z' := congrArg Sigma.fst htag
      exact hzz (hm'.symm.trans hm)
  · intro ⟨z',y⟩
    by_cases hzz : z'=z
    · subst z'
      apply LocalQuad.row_fiber_le_two e (fun x:ℕ => (x:ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h) C B (E:ℤ) (y.val:ℤ) (by positivity)
      intro t ht
      rw [keyJ_eq (ell := ell) (hl t)] at ht
      exact (hQ t).symm.trans (by exact_mod_cast congrArg Fin.val (Sigma.mk.inj_iff.mp ht).2.eq)
    · suffices hf : ∀ t ∈ s, (X).jtag a t ≠ ⟨z',y⟩ by simp [s] at hf ⊢; aesop
      intro t ht htag
      have hm : lab a t = z := (mem_filter.mp ht).2
      have hm' : lab a t = z' := congrArg Sigma.fst htag
      exact hzz (hm'.symm.trans hm)

theorem medium_count {a : A} {z : Z} {E cap : ℕ} (hprof : Profile lab rad a z E)
    (hz : ¬ell z ∣ E) (h : ∀ z,(X).HT L z) (hH : LocalQuad.GoodH (ell z) cap k L (h z))
    (hc : cap ≤ R[a,z].card) (b : Bool) :
    (R[a,z].card:ℝ)/(8*L) ≤ (R[a,z].filter fun t => Layout.bit (h ((X).lab a t) ((X).hk a t)) = b).card := by
  classical
  let s := R[a,z]
  have hs : s.card ≤ k := by simpa [s,positions,RowRegime.fiber] using Finset.card_filter_le (univ : Finset (Fin k)) (lab a · = z)
  have hn : (E:ZMod (ell z)) ≠ 0 := (ZMod.natCast_eq_zero_iff E (ell z)).not.mpr hz
  obtain ⟨C,B,e,hQ⟩ := hprof
  apply hH.row_count_le hc hs e (C:ZMod (ell z)) (B:ZMod (ell z)) (E:ZMod (ell z)) hn b
  intro t
  rw [at_h_eq (lab_pos (rad := rad) (ell := ell) (e t)) h, rad_mod (hQ t)]

/-- Injectivity leaves no repeated tagged keys, regardless of the radius data. -/
theorem protected_injective {a : A} (hf : Function.Injective (lab a)) {n0:ℕ} (hn : 1 ≤ n0)
    {base : Z → Bool} (hbal : Balanced (lab a) base n0)
    {GoodH : (z:Z) → (X).HT L z → Prop} {GoodJ : (z:Z) → (X).Row L M z → Prop} :
    Protected X base GoodH GoodJ a := by
  classical
  have hrow (z : Z) : R[a,z].card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hw (z : Z) : min (R[a,z].card:ℝ) n0 = (R[a,z].card:ℝ) :=
    min_eq_left (by exact_mod_cast (hrow z).trans hn)
  have hall : (k:ℝ)/4 ≤ ∑ z ∈ (X).visited a, min (R[a,z].card:ℝ) (n0:ℝ) := by
    simp_rw [hw]
    have hs := RowRegime.sum_len_real_of_covers univ (lab a) ((X).visited a) (fun t _ => mem_image_of_mem _ (mem_univ t))
    change ∑ z ∈ (X).visited a, (R[a,z].card:ℝ) = _ at hs
    rw [hs]; simp; linarith [show (0 : ℝ) ≤ k by positivity]
  apply Protected.baseline
  intro b
  obtain hm := hbal hall b
  let T := (X).visited a |>.filter (base · ≠ b)
  let S := (univ : Finset (Fin k)).filter (lab a · ∈ T)
  have hs : (k:ℝ)/20 ≤ (S.card:ℝ) := by
    change (k:ℝ)/20 ≤ ∑ z ∈ T, min (R[a,z].card:ℝ) (n0:ℝ) at hm
    simp_rw [hw] at hm
    exact hm.trans_eq (RowRegime.sum_len_real univ (lab a) T)
  refine ⟨S, by linarith [show (0:ℝ)≤k by positivity], fun t ht => (mem_filter.mp (mem_filter.mp ht).2).2, ?_, ?_⟩
  all_goals
    intro v p
    apply le_trans _ (by decide : 1 ≤ 2)
    apply card_le_one.mpr
    intro i hi j hj
    exact hf (congrArg Sigma.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

/-- Convenient predicate expressing the *conclusion* of the local integer-table
condition. Parameterization is arbitrary as long as its values lie in the specified
range and agree with an integer quadratic of nonzero natural leading coefficient. -/
def LongOK {ell H k L M : ℕ} (j0 : ℕ) (h : ZMod ell → Fin L) (w : Fin (H+1) → Fin M) : Prop :=
  ∀ n : ℕ, j0 ≤ n → n ≤ k → ∀ q : Fin n → Fin (H+1), ∀ (C B : ℤ) (E:ℕ),
    E ≠ 0 → (∀ i, ((q i).val:ℤ)=C+B*i.val+(E:ℤ)*(i.val:ℤ)^2) →
    ∀ b : Bool, ∃ i, xor (LocalQuad.hit h ((q i).val:ZMod ell)) (LocalQuad.hit w (q i)) ≠ b

/-- Combine a long-row split with the constant baseline bit on this row. -/
theorem long_witness {a : A} {z : Z} {E j0 : ℕ} {base : Z → Bool}
    (w : ∀ z, (X).Row L M z) (hprof : Profile lab rad a z E) (he : 0<E)
    (hj : LongOK (k:=k) j0 (w z).1 (w z).2) (hc : j0 ≤ R[a,z].card) (b:Bool) :
    ∃ t ∈ R[a,z], (X).col base w a t ≠ b := by
  have hs : R[a,z].card ≤ k := by simpa [positions,RowRegime.fiber] using Finset.card_filter_le (univ : Finset (Fin k)) (lab a · = z)
  obtain ⟨C,B,e,hQ⟩ := hprof
  obtain ⟨j,hj⟩ := hj _ hc hs (fun j => rad a (e j).val) C B E he.ne' hQ (xor (base z) b)
  refine ⟨(e j).val, (e j).property, ?_⟩
  rw [at_col_eq (lab_pos (rad:=rad) (ell:=ell) (e j)) base w]
  change xor (LocalQuad.hit _ _) (LocalQuad.hit _ _) ≠ xor (base z) b at hj
  revert hj
  generalize LocalQuad.hit (w z).1 ((rad a (e j).val).val:ZMod (ell z)) = U
  generalize LocalQuad.hit (w z).2 (rad a (e j).val) = V
  cases base z <;> cases b <;> cases U <;> cases V <;> decide

/-- The protected-row certificate for a profile with common positive quadratic energy.
`eloss`/`closs` bound, respectively, the maximum cost of exceptional primes among the
short ordinary rows and among the capped baseline weights. -/
theorem protected_collided {a : A} {E n0 j0 : ℕ} (he : 0<E)
    (hprof : ∀ z ∈ (X).visited a, Profile lab rad a z E)
    (hpr : ∀ z, (ell z).Prime) (hkell : ∀ z, k ≤ ell z)
    (hL : 0<L)
    (eloss : (((X).visited a |>.filter fun z => ell z ∣ E).card:ℝ)*(j0:ℝ) ≤ (k:ℝ)/4)
    (closs : (((X).visited a |>.filter fun z => ell z ∣ E).card:ℝ)*(n0:ℝ) ≤ (k:ℝ)/40)
    {base : Z → Bool} (hbal : Balanced (lab a) base n0)
    {GoodJ : (z:Z) → (X).Row L M z → Prop}
    (hj : ∀ z (w : (X).Row L M z), GoodJ z w → LongOK (k:=k) j0 w.1 w.2) :
    Protected X base (fun z => LocalQuad.GoodH (ell z) n0 k L) GoodJ a := by
  classical
  let bad := ((X).visited a).filter (fun z => ell z ∣ E)
  have hn z (hz : z ∈ (X).visited a \ bad) : ¬ ell z ∣ E := fun hd =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hd⟩)
  apply protected_of_rows X a base (fun z => LocalQuad.GoodH (ell z) n0 k L) GoodJ bad
    (Nat.cast_nonneg n0) (Nat.cast_nonneg j0) hL eloss closs hbal
  · intro z hz
    exact thin_on_profile (hprof z (mem_sdiff.mp hz).1) he (hn z hz) (hpr z) (hkell z)
  · intro h z hz hH hc b
    apply medium_count (hprof z (mem_sdiff.mp hz).1) (hn z hz) h hH _ b
    exact_mod_cast hc
  · intro w z hz hJ hc b
    apply long_witness w (hprof z hz) he (hj z _ hJ) _ b
    exact_mod_cast hc

end
end Erdos138.RowProtect
