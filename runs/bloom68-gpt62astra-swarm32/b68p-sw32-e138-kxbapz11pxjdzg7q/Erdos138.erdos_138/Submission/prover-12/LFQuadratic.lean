import FormalConjecturesUtil

/-! # Quadratic readout on parallel integer digit fibers

The hypotheses deliberately do not specify a particular primary labeling scheme. -/
namespace Erdos138.LF

open Finset

/-- Quadratic readout of a point in the nonnegative digit box. -/
def normRead {h : ℕ} (x : Fin h → ℕ) : ℕ := ∑ i, x i ^ 2

/-- Integer squared norm of a common numerator direction, reinterpreted in `ℕ` for prime bounds. -/
def slopeNorm {h : ℕ} (v : Fin h → ℤ) : ℕ := (∑ i, v i ^ 2).toNat

@[simp] lemma intCast_slopeNorm {h : ℕ} (v : Fin h → ℤ) :
    (slopeNorm v : ℤ) = ∑ i, v i ^ 2 := Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (v i))

theorem slopeNorm_pos {h : ℕ} {v : Fin h → ℤ} (hv : ∃ i, v i ≠ 0) : 0 < slopeNorm v := by
  obtain ⟨i,hi⟩ := hv
  have h0 : 0 < ∑ j, v j ^ 2 := (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩)
  unfold slopeNorm; omega

theorem slopeNorm_le {h B : ℕ} {v : Fin h → ℤ} (hv : ∀ i, (v i).natAbs ≤ B) :
    slopeNorm v ≤ h * B^2 := by
  have hi (i : Fin h) : v i ^ 2 ≤ (B:ℤ)^2 := by
    have hsq := Nat.pow_le_pow_left (hv i) 2
    have hh : ((v i).natAbs:ℤ)^2 ≤ (B:ℤ)^2 := by exact_mod_cast hsq
    simpa using hh
  have he : (slopeNorm v : ℤ) ≤ (h:ℤ)*B^2 := by
    rw [intCast_slopeNorm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  exact_mod_cast he

theorem normRead_le {h B : ℕ} {x : Fin h → ℕ} (hx : ∀ i, x i ≤ B) : normRead x ≤ h*B^2 := by
  simpa [normRead] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.pow_le_pow_left (hx i) 2)

/-- Equal primary-label fibers have one common digit slope `v/g`. -/
def ParallelDigits {k h : ℕ} {Z : Type*} (L : Fin k → Z) (x : Fin k → Fin h → ℕ)
    (g : ℕ) (v : Fin h → ℤ) : Prop := ∀ t u, L t = L u → ∀ i,
  (g:ℤ) * ((x t i:ℤ)-x u i) = ((t.val:ℤ)-u.val) * v i

/-- Integer identity, including the case of missing primary labels. -/
theorem int_quadratic_on_fiber {k h : ℕ} {Z : Type*} {L : Fin k → Z} {x g v}
    (H : ParallelDigits (h:=h) L x g v) (z : Z) : ∃ B C : ℤ, ∀ t : Fin k, L t = z →
    (g:ℤ)^2 * (normRead (x t) : ℤ) = (slopeNorm v : ℤ)*(t.val:ℤ)^2+B*t.val+C := by
  by_cases hm : ∃ u, L u=z
  · obtain ⟨u,hu⟩ := hm
    let w (i : Fin h) : ℤ := (g:ℤ) * x u i - (u.val:ℤ) * v i
    refine ⟨∑ i, 2*v i*w i,∑ i, w i^2,?_⟩
    intro t ht
    have he (i : Fin h) : (g:ℤ)*x t i = (t.val:ℤ)*v i + w i := by
      dsimp [w]; linarith only [H t u (ht.trans hu.symm) i]
    simp only [normRead,Nat.cast_sum,Nat.cast_pow,intCast_slopeNorm,Finset.mul_sum,
      Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (g:ℤ)^2*(x t i:ℤ)^2 = ((g:ℤ)*x t i)^2 := by ring
      _ = _ := by rw [he]; ring
  · exact ⟨0,0, fun t ht => (hm ⟨t,ht⟩).elim⟩

/-- One polynomial per fiber, with a common leading coefficient over any field in which g≠0. -/
theorem field_quadratic_on_fiber {k h : ℕ} {Z K : Type*} [Field K]
    {L : Fin k → Z} {x g v} (H : ParallelDigits (h:=h) L x g v) (hg : (g:K)≠0) (z : Z) :
    ∃ B C : K, ∀ t : Fin k, L t=z → (normRead (x t):K) =
      ((slopeNorm v:K)/(g:K)^2)*(t.val:K)^2 + B*t.val + C := by
  obtain ⟨b,c,hbc⟩ := int_quadratic_on_fiber H z
  refine ⟨(b:K)/(g:K)^2,(c:K)/(g:K)^2,?_⟩
  intro t ht
  have he := congrArg (Int.castRingHom K) (hbc t ht)
  simp only [map_mul,map_pow,map_add,map_natCast] at he
  field_simp; linear_combination he

section Relations
variable {K : Type*} [CommRing K] [IsDomain K]

/-- Any nonconstant degree-at-most-two expression has no three equal outputs at distinct inputs. -/
theorem no_three_quadratic {A B C x y z : K} (hzc : A≠0 ∨ B≠0) (hxy : x≠y)
    (hxz : x≠z) (hyz : y≠z)
    (h₁ : A*x^2+B*x+C=A*y^2+B*y+C) (h₂ : A*x^2+B*x+C=A*z^2+B*z+C) : False := by
  have eq1 : A*(x+y)+B=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(A*(x+y)+B)=0 by linear_combination h₁)).resolve_left (sub_ne_zero.mpr hxy)
  have eq2 : A*(x+z)+B=0 := by
    apply (mul_eq_zero.mp (show (x-z)*(A*(x+z)+B)=0 by linear_combination h₂)).resolve_left (sub_ne_zero.mpr hxz)
  have hA : A=0 := (mul_eq_zero.mp (show A*(y-z)=0 by linear_combination eq1-eq2)).resolve_right (sub_ne_zero.mpr hyz)
  simp_all

/-- Agreement at three distinct sites determines all coefficients. -/
theorem quadratic_ext_three {A B C A' B' C' x y z : K} (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (h₀ : A*x^2+B*x+C=A'*x^2+B'*x+C') (h₁ : A*y^2+B*y+C=A'*y^2+B'*y+C')
    (h₂ : A*z^2+B*z+C=A'*z^2+B'*z+C') : A=A' ∧ B=B' ∧ C=C' := by
  by_cases hA : A=A'
  · by_cases hB : B=B'
    · exact ⟨hA,hB,by simpa [hA,hB] using h₀⟩
    · exact (no_three_quadratic (A:=A-A') (B:=B-B') (C:=C-C') (Or.inr (sub_ne_zero.mpr hB))
        hxy hxz hyz (by linear_combination h₀-h₁) (by linear_combination h₀-h₂)).elim
  · exact (no_three_quadratic (A:=A-A') (B:=B-B') (C:=C-C') (Or.inl (sub_ne_zero.mpr hA))
        hxy hxz hyz (by linear_combination h₀-h₁) (by linear_combination h₀-h₂)).elim

/-- Restrict to an arbitrary subset of positions; the bound still applies. -/
theorem quadratic_filter_card_le_two {ι : Type*} [DecidableEq ι] {I : Finset ι} {u : ι → K}
    {A B C a : K} (hzc : A≠0 ∨ B≠0) (hu : Function.Injective u) [DecidableEq K] :
    (I.filter fun t => A*(u t)^2+B*u t+C=a).card ≤ 2 := by
  by_contra! h
  obtain ⟨s,t,w,hs,ht,hw,hst,hsw,htw⟩ := Finset.two_lt_card_iff.mp h
  exact no_three_quadratic hzc (hu.ne hst) (hu.ne hsw) (hu.ne htw)
    ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
    ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hw).2.symm)
end Relations

/-- Each integer output (L,Q) can be used at most twice in a window. -/
theorem int_pair_multiplicity {k h : ℕ} {Z : Type*} [DecidableEq Z]
    {L : Fin k → Z} {x g v} (H : ParallelDigits (h:=h) L x g v) (hg : 0<g)
    (hv : 0 < slopeNorm v) (z : Z) (y : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter fun t => L t=z ∧ normRead (x t)=y).card ≤ 2 := by
  classical
  let A : ℚ := (slopeNorm v:ℚ)/(g:ℚ)^2
  have hA : A≠0 := by dsimp [A]; positivity
  obtain ⟨B,C,HBC⟩ := field_quadratic_on_fiber (K:=ℚ) H (by positivity) z
  have hinj : Function.Injective (fun t : Fin k => (t.val : ℚ)) := fun u w he =>
    Fin.ext (Nat.cast_injective (R:=ℚ) he)
  apply le_trans _ (quadratic_filter_card_le_two (I:=Finset.univ) (A:=A) (B:=B) (C:=C) (a:=(y:ℚ)) (Or.inl hA) hinj)
  apply Finset.card_le_card
  intro t ht
  have ⟨_,hL,hy⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (HBC t hL).symm.trans (by rw [hy])⟩

/-- The static branch consumes a prime divisor of the shared numerator, and otherwise each
modular label has multiplicity at most two. Coefficients depend only on the particular fiber. -/
theorem mod_fiber_dichotomy {k h p : ℕ} [Fact p.Prime] {Z : Type*} [DecidableEq Z]
    {L : Fin k → Z} {x g v} (H : ParallelDigits (h:=h) L x g v) (hg : 0<g) (hgp : g<p)
    (hkp : k≤p) (z : Z) : ∃ B C : ZMod p,
    (∀ t, L t=z → (normRead (x t):ZMod p) =
      ((slopeNorm v:ZMod p)/(g:ZMod p)^2)*(t.val:ZMod p)^2+B*t.val+C) ∧
    ((p∣slopeNorm v ∧ ∀ t, L t=z → (normRead (x t):ZMod p)=C) ∨
     ∀ y : ZMod p, ((Finset.univ : Finset (Fin k)).filter
         fun t => L t=z ∧ (normRead (x t):ZMod p)=y).card ≤ 2) := by
  classical
  let A : ZMod p := (slopeNorm v:ZMod p)/(g:ZMod p)^2
  have hgc : (g:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff g p).not.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)
  obtain ⟨B,C,HBC⟩ := field_quadratic_on_fiber (K:=ZMod p) H hgc z
  refine ⟨B,C,HBC,?_⟩
  by_cases hA : A ≠ 0 ∨ B ≠ 0
  · right; intro y
    have hinj : Function.Injective (fun t : Fin k => (t.val : ZMod p)) := by
      intro u w he; exact Fin.ext (((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
        (u.isLt.trans_le hkp) (w.isLt.trans_le hkp))
    apply le_trans _ (quadratic_filter_card_le_two (I:=Finset.univ) (A:=A) (B:=B) (C:=C) (a:=y) hA hinj)
    apply Finset.card_le_card
    intro t ht
    have ⟨_,hL,hy⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(HBC t hL).symm.trans hy⟩
  · push Not at hA
    have hγ : (slopeNorm v:ZMod p) = 0 := (div_eq_zero_iff.mp hA.1).resolve_right (pow_ne_zero 2 hgc)
    refine Or.inl ⟨(ZMod.natCast_eq_zero_iff ..).mp hγ,?_⟩
    intro t ht
    simpa [hγ,hA.2] using HBC t ht

/-- Library of possible residue profiles on one fixed set of time indices. -/
noncomputable def modQProfiles {k : ℕ} (p : ℕ) (I : Finset (Fin k)) : Finset (I → ZMod p) := by
  classical
  by_cases hp : p=0
  · exact ∅
  · letI : NeZero p := ⟨hp⟩
    exact (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).image fun c t =>
      c.1 * (t.val.val : ZMod p)^2 + c.2.1*t.val.val+c.2.2

theorem modQProfiles_card {k p : ℕ} (I : Finset (Fin k)) : (modQProfiles p I).card ≤ p^3 := by
  classical
  by_cases hp : p=0
  · simp [modQProfiles,hp]
  · letI : NeZero p := ⟨hp⟩
    simp only [modQProfiles,dif_neg hp]
    apply Finset.card_image_le.trans
    simp [pow_succ, mul_assoc]

theorem mod_profile_mem {k h p : ℕ} [Fact p.Prime] {Z : Type*} {L : Fin k → Z} {x g v}
    (H : ParallelDigits (h:=h) L x g v) (hg : 0<g) (hgp : g<p) {z : Z} {I : Finset (Fin k)}
    (hI : ∀ t∈I, L t=z) : (fun t : I => (normRead (x t.val):ZMod p)) ∈ modQProfiles p I := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hgc : (g:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff g p).not.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)
  obtain ⟨B,C,HBC⟩ := field_quadratic_on_fiber (K:=ZMod p) H hgc z
  simp only [modQProfiles,dif_neg hp.ne_zero]
  exact Finset.mem_image.mpr ⟨⟨_,B,C⟩,mem_univ _,funext (fun t => (HBC _ (hI _ t.property)).symm)⟩

/-- All bounded integer words on a fixed time set which are restrictions of quadratic
polynomials over the rationals. Interpolation costs at most three entries of the output range. -/
noncomputable def intQProfiles {k : ℕ} (m : ℕ) (I : Finset (Fin k)) : Finset (I → Fin m) := by
  classical
  exact Finset.univ.filter (fun f => ∃ A B C : ℚ, ∀ t : I,
    ((f t).val:ℚ) = A*(t.val.val:ℚ)^2 + B*t.val.val + C)

theorem intQProfiles_card {k m : ℕ} (hm : 0 < m) (I : Finset (Fin k)) :
    (intQProfiles m I).card ≤ m^3 := by
  classical
  by_cases hI : I.card≤2
  · apply (Finset.card_le_univ _).trans
    simpa using Nat.pow_le_pow_right hm (show I.card≤3 by omega)
  · obtain ⟨s,t,w,hs,ht,hw,hst,hsw,htw⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < I.card)
    let u₀ : I := ⟨s,hs⟩; let u₁ : I := ⟨t,ht⟩; let u₂ : I := ⟨w,hw⟩
    let key (f : intQProfiles m I) : Fin m × Fin m × Fin m := (f.val u₀,f.val u₁,f.val u₂)
    have inj : Function.Injective key := by
      intro f g he
      have ee₀ : f.val u₀ = g.val u₀ := congrArg Prod.fst he
      have ee₁ : f.val u₁ = g.val u₁ := congrArg (Prod.fst ∘ Prod.snd) he
      have ee₂ : f.val u₂ = g.val u₂ := congrArg (Prod.snd ∘ Prod.snd) he
      obtain ⟨_,A,B,C,hf⟩ := Finset.mem_filter.mp f.property
      obtain ⟨_,a,b,c,hg⟩ := Finset.mem_filter.mp g.property
      have hne {u v : Fin k} (h : u≠v) : (u.val:ℚ)≠v.val := fun he => h (Fin.ext (Nat.cast_injective (R:=ℚ) he))
      have e₀ := (hf u₀).symm.trans ((congrArg (fun a : Fin m => (a.val : ℚ)) ee₀).trans (hg u₀))
      have e₁ := (hf u₁).symm.trans ((congrArg (fun a : Fin m => (a.val : ℚ)) ee₁).trans (hg u₁))
      have e₂ := (hf u₂).symm.trans ((congrArg (fun a : Fin m => (a.val : ℚ)) ee₂).trans (hg u₂))
      obtain ⟨rfl,rfl,rfl⟩ := quadratic_ext_three (hne hst) (hne hsw) (hne htw) e₀ e₁ e₂
      exact Subtype.ext (funext (fun i => Fin.ext (Nat.cast_injective (R:=ℚ) ((hf i).trans (hg i).symm))))
    simpa [pow_succ,mul_assoc] using Fintype.card_le_of_injective key inj

theorem int_profile_mem {k h m : ℕ} {Z : Type*} {L : Fin k → Z} {x g v}
    (H : ParallelDigits (h:=h) L x g v) (hg : 0<g) {z : Z} {I : Finset (Fin k)}
    (hI : ∀ t∈I, L t=z) (hb : ∀ t∈I, normRead (x t) < m) :
    (fun t : I => (⟨normRead (x t.val), hb _ t.property⟩ : Fin m)) ∈ intQProfiles m I := by
  classical
  obtain ⟨B,C,HBC⟩ := field_quadratic_on_fiber (K:=ℚ) H (by positivity) z
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,B,C,fun t => HBC _ (hI _ t.property)⟩

end Erdos138.LF
