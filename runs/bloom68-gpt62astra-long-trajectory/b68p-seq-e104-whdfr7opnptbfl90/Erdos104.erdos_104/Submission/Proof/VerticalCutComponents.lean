import Submission.Proof.VerticalCutRelative
import Submission.Proof.VerticalCutBezout
import Submission.Proof.VerticalCutGraph

/-! Real component equations; the mixed plane count needs no irreducibility
over the algebraic closure. Repeated factors are paid only once. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial HamPartition UniqueFactorizationMonoid
open scoped Classical

def baseIx (j : Fin 2) : Fin 4 := ⟨j.val,by omega⟩
theorem baseIx_inj : Function.Injective baseIx := fun _ _ e ↦ Fin.ext (congrArg (Fin.val (n := 4)) e)
def cylinder (q : PP) : P4 := rename baseIx q

theorem prime_cylinder {q : PP} (irr : Irreducible q) : Prime (cylinder q) := by
  let e := Equiv.ofInjective baseIx baseIx_inj
  have p : Prime (rename e q) := (MulEquiv.prime_iff (renameEquiv ℝ e)).mpr irr.prime
  have h := (prime_rename_iff (Set.range baseIx)).mpr p; rwa [rename_rename] at h

theorem axis {q : PP} (ir : Irreducible q) : ∃ j : Fin 2, 0<q.degreeOf j ∧ q.totalDegree≤2*q.degreeOf j := by
  have high : q.totalDegree ≤ q.degreeOf 0+q.degreeOf 1 := by
    apply Finset.sup_le; intro s hs; rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]; exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hs) (degreeOf_le_iff.mp le_rfl _ hs)
  have pos : 0<q.totalDegree := by
    by_contra! low; have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero low); apply ir.not_isUnit
    have nz : q.coeff 0 ≠ 0 := fun h ↦ ir.ne_zero (eq.trans (by rw [h,map_zero])); rw [eq]; exact (isUnit_iff_ne_zero.mpr nz).map C
  rcases le_total (q.degreeOf 0) (q.degreeOf 1) with le|le; exact ⟨1,by omega,by omega⟩; exact ⟨0,by omega,by omega⟩

local instance : NormalizationMonoid PP := Classical.choice inferInstance

def components (q : PP) := (normalizedFactors q).toFinset

theorem comp_ir {q f : PP} (h : f∈components q) : Irreducible f := irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp h)
theorem comp_apart {q f g : PP} (hf : f∈components q) (hg : g∈components q) (ne : f≠g) : ¬Associated f g :=
  fun eq ↦ ne (mem_normalizedFactors_eq_of_associated (Multiset.mem_toFinset.mp hf) (Multiset.mem_toFinset.mp hg) eq)

theorem comp_zero {q : PP} (nz : q≠0) {x : XY} (z : eval x q=0) : ∃ f∈components q,eval x f=0 := by
  have h := ((prod_normalizedFactors nz).map (eval x)).eq_zero_iff.mpr z; rw [map_multiset_prod] at h
  obtain ⟨f,hf,eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h); exact ⟨f,Multiset.mem_toFinset.mpr hf,eq⟩

theorem comp_degree {q : PP} (nz : q≠0) : ∑ f ∈ components q, f.totalDegree ≤ q.totalDegree := by
  let M := normalizedFactors q
  have mul (s : Multiset PP) (nn : ∀ f∈s,f≠0) : s.prod.totalDegree=(s.map totalDegree).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p ps ih =>
      have h : ∀ f∈ps,f≠0 := fun f hf ↦ nn f (Multiset.mem_cons_of_mem hf)
      rw [Multiset.prod_cons,totalDegree_mul_of_isDomain (nn _ (Multiset.mem_cons_self ..)) (Multiset.prod_ne_zero fun hm ↦ h _ hm rfl),ih h]; simp
  have nn : ∀ f∈M,f≠0 := fun f h ↦ (irreducible_of_normalized_factor f h).ne_zero
  have prod := prod_normalizedFactors nz; obtain ⟨u,eq⟩ := prod; change M.prod * ↑u=q at eq
  have d : M.prod.totalDegree ≤ q.totalDegree := by rw [←eq,totalDegree_mul_of_isDomain (Multiset.prod_ne_zero fun hm ↦ nn _ hm rfl) u.ne_zero]; omega
  rw [mul M nn,Finset.sum_multiset_map_count] at d; apply le_trans _ d; apply sum_le_sum; intro f hf
  exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf))

/-- A base and a fine cut on the same component, with independent caps.
The coarse partition is bought solely from `B`, not the marks `M`. -/
structure Factors (d : ℕ) where
  len : ℕ
  f : Fin len → HamPartition.Poly d
abbrev Factors.degree {d : ℕ} (p : Factors d) := PacketBlock.cost p.f
abbrev Factors.wall {d : ℕ} (p : Factors d) := HamPartition.wall p.f

structure RelCuts (q : PP) where
  coarse : Factors 2
  fine : Factors 4
  properBase : ¬q ∣ coarse.wall
  properCylinder : ¬cylinder q ∣ fine.wall

/-- Coarse choice: NO mark pool, fine equation or fine address is an argument. -/
theorem coarse_cut {I : Type*} (q : PP) (ir : Irreducible q) (B : Finset I) (b : I → XY) {t : ℕ} (tp : 0<t) :
    ∃ c : Factors 2, ¬q∣c.wall ∧ (∀ j,(leafPool B b c.f j).card≤t) ∧
      t*q.totalDegree*(c.degree+1) ≤ 72*(t*q.totalDegree^2+B.card) := by
  obtain ⟨j,hj,high⟩ := axis ir
  obtain ⟨k,A,g,gn,ga,gc,gb⟩ := Relative.partition (a := 1) (by decide) q ir.prime j B b t tp hj
  refine ⟨⟨k,g⟩,gn,gc,?_⟩; change t*q.totalDegree*(PacketBlock.cost g+1) ≤ _; change PacketBlock.cost g≤A at ga
  norm_num at gb
  nlinarith only [gb,Nat.mul_le_mul (Nat.mul_le_mul_left t high) (Nat.add_le_add_right ga 1),Nat.mul_le_mul_left t (Nat.pow_le_pow_left (degreeOf_le_totalDegree q j) 2)]

theorem fine_cut {J : Type*} (q : PP) (ir : Irreducible q) (M : Finset J) (x : J → V 4) {t : ℕ} (tp : 0<t) :
    ∃ f : Factors 4, ¬cylinder q∣f.wall ∧ (∀ j,(leafPool M x f.f j).card≤t^2) ∧
      t^2*q.totalDegree*(f.degree+1)^3 ≤ 1149984*(t^2*q.totalDegree^4+M.card) := by
  obtain ⟨j,hj,high⟩ := axis ir
  have eq : (cylinder q).degreeOf (baseIx j)=q.degreeOf j := degreeOf_rename_of_injective baseIx_inj _
  obtain ⟨m,L,p,pn,pl,pc,pb⟩ := Relative.partition (a := 3) (by decide) (cylinder q) (prime_cylinder ir) (baseIx j) M x (t^2) (by positivity) (eq ▸ hj)
  refine ⟨⟨m,p⟩,pn,pc,?_⟩; change t^2*q.totalDegree*(PacketBlock.cost p+1)^3 ≤ _; change PacketBlock.cost p≤L at pl
  rw [eq] at pb; norm_num at pb
  nlinarith only [pb,Nat.mul_le_mul (Nat.mul_le_mul_left (t^2) high) (Nat.pow_le_pow_left (Nat.add_le_add_right pl 1) 3),Nat.mul_le_mul_left (t^2) (Nat.pow_le_pow_left (degreeOf_le_totalDegree q j) 4)]

/-- The coarse projection is definitionally the same for EVERY fine roster. -/
def relativeCuts {I J : Type*} (q : PP) (ir : Irreducible q) (B : Finset I) (b : I → XY) (M : Finset J) (x : J → V 4) {t : ℕ} (tp : 0<t) : RelCuts q :=
  ⟨(coarse_cut q ir B b tp).choose,(fine_cut q ir M x tp).choose,(coarse_cut q ir B b tp).choose_spec.1,(fine_cut q ir M x tp).choose_spec.1⟩

theorem rel_cuts {I J : Type*} (q : PP) (ir : Irreducible q) (B : Finset I) (b : I → XY) (M : Finset J) (x : J → V 4) {t : ℕ} (tp : 0<t) :
    let F := relativeCuts q ir B b M x tp
    (∀ j,(leafPool B b F.coarse.f j).card≤t) ∧ (∀ j,(leafPool M x F.fine.f j).card≤t^2) ∧
    t*q.totalDegree*(F.coarse.degree+1) ≤ 72*(t*q.totalDegree^2+B.card) ∧
    t^2*q.totalDegree*(F.fine.degree+1)^3 ≤ 1149984*(t^2*q.totalDegree^4+M.card) :=
  ⟨(coarse_cut q ir B b tp).choose_spec.2.1,(fine_cut q ir M x tp).choose_spec.2.1,
    (coarse_cut q ir B b tp).choose_spec.2.2,(fine_cut q ir M x tp).choose_spec.2.2⟩

end
end Research104.VerticalCut
