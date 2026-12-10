import Submission.ECommon

/-! Quadratic words, their finite families of image sets, and multiplicity bounds. -/

namespace E138
open Finset

/-- Map a nonnegative integer into a common finite table. -/
def site (M n : ℕ) : Fin (M+1) := ⟨min n M, by omega⟩

theorem site_val {M n : ℕ} (hn : n ≤ M) : (site M n).val = n := min_eq_left hn

def msite (M p n : ℕ) : Fin (M+1) := site M (n % p)

structure QuadRep {Y : Type*} {k : ℕ} (w : Fin k → Y) (z : Fin k → ℕ) (A : ℕ) (y : Y) where
  enum : Fin (fiber w y).card ≃ ↥(fiber w y)
  b : ℤ
  c : ℤ
  eqn : ∀ j, (z (enum j).1 : ℤ) = (A : ℤ) * (j.val : ℤ)^2 + b * (j.val : ℤ) + c

noncomputable def QuadraticFiber.rep {Y : Type*} {k : ℕ} {w : Fin k → Y} {z : Fin k → ℕ}
    {A : ℕ} {y : Y} (h : QuadraticFiber w z A y) : QuadRep w z A y :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec⟩

/-- No fiber of a nonconstant quadratic with nonzero quadratic term contains three
points of an integral domain. -/
theorem quadratic_three {R : Type*} [CommRing R] [IsDomain R] {a b c x y z : R}
    (ha : a ≠ 0) (xy : x ≠ y) (xz : x ≠ z)
    (hxy : a*x^2+b*x+c = a*y^2+b*y+c) (hxz : a*x^2+b*x+c = a*z^2+b*z+c) : y = z := by
  have slope (u : R) (hxu : x ≠ u) (h : a*x^2+b*x+c = a*u^2+b*u+c) : a*(x+u)+b=0 := by
    have eqn : (x-u)*(a*(x+u)+b)=0 := by linear_combination h
    exact (mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr hxu)
  apply mul_left_cancel₀ ha
  linear_combination slope y xy hxy - slope z xz hxz

theorem bound_card_from_fibers {ι Z : Type*} [DecidableEq Z]
    (s : Finset ι) (f : ι → Z) (h : ∀ z, (s.filter fun i => f i = z).card ≤ 2) :
    s.card ≤ 2 * (s.image f).card := by
  calc
    _ = _ := card_eq_sum_card_image f s
    _ ≤ ∑ _z ∈ s.image f, 2 := sum_le_sum fun z _ ↦ h z
    _ = _ := by simp [Nat.mul_comm]

noncomputable def intSets (R k H : ℕ) : Finset (Finset (Fin (R+1))) := by
  classical
  let F := (range (k+1) ×ˢ (range (R+1) ×ˢ (Icc (-2*(R:ℤ)) (2*R) ×ˢ range (R+1)))).image
    (fun (u : ℕ × ℕ × ℤ × ℕ) ↦
      (range u.1).image (fun (j : ℕ) ↦ site R ((u.2.1:ℤ)*j^2+u.2.2.1*j+u.2.2.2).toNat))
  exact F.filter fun s => H ≤ 2*s.card

noncomputable def modSets (M p k T : ℕ) [NeZero p] : Finset (Finset (Fin (M+1))) := by
  classical
  let F := (range (k+1) ×ˢ (univ : Finset (ZMod p × ZMod p × ZMod p))).image
    (fun (u : ℕ × ZMod p × ZMod p × ZMod p) ↦
      (range u.1).image (fun (j : ℕ) ↦ site M (u.2.1*(j:ZMod p)^2+u.2.2.1*j+u.2.2.2).val))
  exact F.filter fun s => T ≤ 2*s.card

theorem card_intSets (R k H : ℕ) : (intSets R k H).card ≤ (k+1)*((R+1)*((4*R+1)*(R+1))) := by
  classical
  apply (card_filter_le ..).trans (card_image_le.trans ?_)
  simp only [card_product, card_range, Int.card_Icc]
  have : (2*(R:ℤ)+1 - -2*R).toNat = 4*R+1 := by omega
  rw [this]

theorem card_modSets (M p k T : ℕ) [NeZero p] : (modSets M p k T).card ≤ (k+1)*p^3 := by
  classical
  apply (card_filter_le ..).trans (card_image_le.trans ?_)
  simp [ZMod.card, pow_succ, Nat.mul_assoc]

@[simp] theorem intSets_size {R k H : ℕ} {s} (hs : s ∈ intSets R k H) : H ≤ 2*#s :=
  (mem_filter.mp hs).2

@[simp] theorem modSets_size {M p k T : ℕ} [NeZero p] {s} (hs : s ∈ modSets M p k T) : T ≤ 2*#s :=
  (mem_filter.mp hs).2

variable {Y : Type*} [DecidableEq Y] {k : ℕ} {w : Fin k → Y} {z : Fin k → ℕ} {A : ℕ} {y : Y}

omit [DecidableEq Y] in
theorem QuadRep.int_mult (P : QuadRep w z A y) (ha : 0 < A) {R : ℕ} (hz : ∀ i, z i ≤ R)
    (v : Fin (R+1)) : ((fiber w y).filter fun i => site R (z i) = v).card ≤ 2 := by
  classical
  by_contra! H
  obtain ⟨u1,h1,u2,h2,u3,h3,h12,h13,h23⟩ := two_lt_card.mp H
  have ht {i} (hi : i ∈ (fiber w y).filter fun j => site R (z j) = v) : z i = v.val :=
    (site_val (hz i)).symm.trans (congrArg Fin.val (mem_filter.mp hi).2)
  let r1 := P.enum.symm ⟨u1,(mem_filter.mp h1).1⟩
  let r2 := P.enum.symm ⟨u2,(mem_filter.mp h2).1⟩
  let r3 := P.enum.symm ⟨u3,(mem_filter.mp h3).1⟩
  have e1 := P.eqn r1; have e2 := P.eqn r2; have e3 := P.eqn r3
  simp only [r1,r2,r3,Equiv.apply_symm_apply] at e1 e2 e3
  nth_rw 1 [ht h1] at e1; nth_rw 1 [ht h2] at e2; nth_rw 1 [ht h3] at e3
  have ri : Function.Injective (fun i : Fin (fiber w y).card => (i.val : ℤ)) :=
    by intro i j h; apply Fin.ext; exact Int.ofNat_inj.mp h
  have I12 : r1 ≠ r2 := fun h => h12 (congrArg Subtype.val (P.enum.symm.injective h))
  have I13 : r1 ≠ r3 := fun h => h13 (congrArg Subtype.val (P.enum.symm.injective h))
  have h := quadratic_three (a := (A:ℤ)) (by positivity) (ri.ne I12) (ri.ne I13)
    (e1.symm.trans e2) (e1.symm.trans e3)
  exact h23 (congrArg Subtype.val (P.enum.symm.injective (ri h)))

omit [DecidableEq Y] in
private theorem quadModEval (P : QuadRep w z A y) {p : ℕ} (j : Fin (fiber w y).card) :
    ((z (P.enum j).1 : ℕ) : ZMod p) =
      (A : ZMod p) * (j.val : ZMod p)^2 + (P.b : ZMod p)*j.val + P.c := by
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) (P.eqn j)

omit [DecidableEq Y] in
theorem QuadRep.mod_mult (P : QuadRep w z A y) {M p : ℕ} (hp : p.Prime) (hkp : k ≤ p)
    (hpM : p ≤ M) (ha : ¬ p ∣ A) (v : Fin (M+1)) :
    ((fiber w y).filter fun i => msite M p (z i) = v).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcard : (fiber w y).card ≤ k := (card_le_univ _).trans_eq (by simp)
  by_contra! H
  obtain ⟨u1,h1,u2,h2,u3,h3,h12,h13,h23⟩ := two_lt_card.mp H
  have ht {i} (hi : i ∈ (fiber w y).filter fun j => msite M p (z j) = v) :
      (z i : ZMod p) = (v.val : ZMod p) := by
    have h := congrArg Fin.val (mem_filter.mp hi).2
    rw [msite, site_val ((Nat.mod_lt _ hp.pos).le.trans hpM)] at h
    rw [← h, ZMod.natCast_mod]
  let r1 := P.enum.symm ⟨u1,(mem_filter.mp h1).1⟩
  let r2 := P.enum.symm ⟨u2,(mem_filter.mp h2).1⟩
  let r3 := P.enum.symm ⟨u3,(mem_filter.mp h3).1⟩
  have e1 := quadModEval P (p:=p) r1; have e2 := quadModEval P (p:=p) r2
  have e3 := quadModEval P (p:=p) r3
  simp only [r1,r2,r3,Equiv.apply_symm_apply] at e1 e2 e3
  rw [ht h1] at e1; rw [ht h2] at e2; rw [ht h3] at e3
  have ri : Function.Injective (fun i : Fin (fiber w y).card => (i.val : ZMod p)) := by
    intro i j h; apply Fin.ext
    simpa [ZMod.val_natCast_of_lt (i.isLt.trans_le (hcard.trans hkp)),
      ZMod.val_natCast_of_lt (j.isLt.trans_le (hcard.trans hkp))] using congrArg ZMod.val h
  have I12 : r1 ≠ r2 := fun h => h12 (congrArg Subtype.val (P.enum.symm.injective h))
  have I13 : r1 ≠ r3 := fun h => h13 (congrArg Subtype.val (P.enum.symm.injective h))
  have h := quadratic_three (a := (A:ZMod p)) ((ZMod.natCast_eq_zero_iff A p).not.mpr ha)
    (ri.ne I12) (ri.ne I13) (e1.symm.trans e2) (e1.symm.trans e3)
  exact h23 (congrArg Subtype.val (P.enum.symm.injective (ri h)))

private theorem image_by_enum {ι Z : Type*} [DecidableEq Z] (s : Finset ι) (l : ℕ)
    (enum : Fin l ≃ ↥s) (f : ι → Z) (g : ℕ → Z) (H : ∀ j, f (enum j).val = g j.val) :
    s.image f = (range l).image g := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    let j := enum.symm ⟨i,hi⟩
    exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt, by simpa [j] using (H j).symm⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    let j : Fin l := ⟨i,mem_range.mp hi⟩
    exact mem_image.mpr ⟨(enum j).val,(enum j).property,H j⟩

omit [DecidableEq Y] in
theorem QuadRep.int_image_mem (P : QuadRep w z A y) (ha : 0 < A) {R H : ℕ}
    (hA : A ≤ R) (hz : ∀ i, z i ≤ R) (hh : H ≤ (fiber w y).card) (hH : 2 ≤ H) :
    (fiber w y).image (fun i ↦ site R (z i)) ∈ intSets R k H := by
  classical
  let l := (fiber w y).card
  have hl : l ≤ k := (card_le_univ _).trans_eq (by simp)
  have hlen : 2 ≤ l := hH.trans hh
  let j0 : Fin l := ⟨0,by omega⟩
  let j1 : Fin l := ⟨1,by omega⟩
  have h0 : (z (P.enum j0).1 : ℤ) = P.c := by simpa [j0] using P.eqn j0
  have h1 : (z (P.enum j1).1 : ℤ) = (A:ℤ)+P.b+P.c := by simpa [j1] using P.eqn j1
  have hc := hz (P.enum j0).1; have hb := hz (P.enum j1).1
  have hc' : P.c.toNat ≤ R := by omega
  have hc'' : (P.c.toNat:ℤ) = P.c := by omega
  have hb' : -2*(R:ℤ) ≤ P.b ∧ P.b ≤ 2*R := by omega
  refine mem_filter.mpr ⟨?_,hh.trans (bound_card_from_fibers _ _ (P.int_mult ha hz))⟩
  refine mem_image.mpr ⟨(l,A,P.b,P.c.toNat),?_,?_⟩
  · simpa only [mem_product,mem_range,mem_Icc,Nat.lt_succ_iff] using And.intro hl ⟨hA,hb',hc'⟩
  · symm
    apply image_by_enum _ l P.enum
    intro j
    simp only [hc'', ← P.eqn, Int.toNat_natCast]

omit [DecidableEq Y] in
theorem QuadRep.mod_image_mem (P : QuadRep w z A y) {M p T : ℕ} [NeZero p]
    (hp : p.Prime) (hkp : k ≤ p) (hpM : p ≤ M) (hA : ¬p ∣ A) (hh : T ≤ (fiber w y).card) :
    (fiber w y).image (fun i ↦ msite M p (z i)) ∈ modSets M p k T := by
  classical
  let l := (fiber w y).card
  have hl : l ≤ k := (card_le_univ _).trans_eq (by simp)
  refine mem_filter.mpr ⟨?_, hh.trans (bound_card_from_fibers _ _ (P.mod_mult hp hkp hpM hA))⟩
  refine mem_image.mpr ⟨(l,(A:ZMod p),(P.b:ZMod p),(P.c:ZMod p)),?_,?_⟩
  · simp [hl]
  · symm
    apply image_by_enum _ l P.enum
    intro j
    simp only [msite, ←quadModEval P (p:=p) j, ZMod.val_natCast]

end E138
