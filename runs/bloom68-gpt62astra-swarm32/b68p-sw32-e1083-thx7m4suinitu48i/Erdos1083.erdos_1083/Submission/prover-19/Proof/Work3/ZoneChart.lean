import Submission.Proof.Work.BareWitness

/-! .                                                             

                                                                                          
                                                                                            
                                                                                            
                                                                                             
                             -/

namespace Erdos1083.ZoneChart
open Matrix BareWitness
open scoped BigOperators Matrix
noncomputable section

variable {ι κ : Type*}

@[simp] lemma twist_smul [DecidableEq ι] (i j : ι) (c : Bool) (t : ℝ) (w : Vec ι) :
    twist i j c (t • w) = t • twist i j c w := by
  funext k; by_cases h : c = true ∧ k = i <;> simp [twist,h]

private lemma test_smul [Fintype ι] (M : Mat ι) {v w : Vec ι} (h : Test M v w) (t : ℝ) :
    Test M (t • v) (t • w) := by
  unfold Test at *
  rw [← smul_add, ← smul_sub, Matrix.mulVec_smul, h]

private lemma exists_one [Fintype ι] [DecidableEq ι] {v w : Vec ι} (hw : w ≠ 0)
    (hn : v ⬝ᵥ v = w ⬝ᵥ w) :
    ∃ i j : ι, ∃ c : Bool, ∃ M : Mat ι, Simple M ∧ Test M v (twist i j c w) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  obtain ⟨c,hc⟩ : ∃ c : Bool, v+twist i i c w ≠ 0 := by
    by_contra! h
    have h1 := congrFun (h false) i
    have h2 := congrFun (h true) i
    simp only [Pi.add_apply, twist, Bool.false_eq_true, false_and, if_false,
      true_and, if_true, Equiv.swap_self, Equiv.refl_apply,
      Pi.zero_apply] at h1 h2
    exact hi (by linarith)
  let w' := twist i i c w
  let p := v - w'
  let s := v + w'
  have hs : s ⬝ᵥ s ≠ 0 := (not_congr dotProduct_self_eq_zero).mpr hc
  have hz : p ⬝ᵥ s = 0 := by
    simp only [p,s,sub_dotProduct,dotProduct_add,w',twist_dot]
    rw [dotProduct_comm (twist i i c w) v, hn]; ring
  let t := (s ⬝ᵥ s)⁻¹ • s
  refine ⟨i,i,c,wedge p t,⟨p,t,rfl⟩,?_⟩
  change (wedge p t).mulVec s = p
  simp [wedge_mulVec, t, hz, hs]

/-- .                                                                                   -/
theorem exists_pair [Fintype ι] [DecidableEq ι] {v w u z : Vec ι} (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : v ⬝ᵥ v = w ⬝ᵥ w) (hy : u ⬝ᵥ u = z ⬝ᵥ z) (hxy : v ⬝ᵥ u = w ⬝ᵥ z) :
    ∃ i j : ι, ∃ c : Bool, ∃ M : Mat ι,
      Simple M ∧ Test M v (twist i j c w) ∧ Test M u (twist i j c z) := by
  by_cases h : ∃ t : ℝ, u = t • v ∧ z = t • w
  · obtain ⟨t,rfl,rfl⟩ := h
    obtain ⟨i,j,c,M,hM,hm⟩ := exists_one hw hx
    exact ⟨i,j,c,M,hM,hm,by simpa only [twist_smul] using test_smul M hm t⟩
  obtain ⟨i,j,c,_,M,hM,hm,hm'⟩ := exists_chart hv hw h hx hy hxy
  exact ⟨i,j,c,M,hM,hm,hm'⟩

/-- .                                                                                 -/
def extend (v : Vec ι) (t : ℝ) : Vec (Option ι) := fun i => i.elim t v

@[simp] lemma extend_some (v : Vec ι) (t : ℝ) (i : ι) : extend v t (some i) = v i := rfl
@[simp] lemma extend_none (v : Vec ι) (t : ℝ) : extend v t none = t := rfl
@[simp] lemma extend_dot [Fintype ι] (u v : Vec ι) (a b : ℝ) :
    extend u a ⬝ᵥ extend v b = a*b + u ⬝ᵥ v := by
  unfold dotProduct; rw [Fintype.sum_option]; rfl

private lemma sq_nonneg [Fintype κ] (g : Vec κ) : 0 ≤ g ⬝ᵥ g :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)

/-- .                                                                      -/
theorem exists_dir [Fintype κ] [Nonempty κ] (g : Vec κ) :
    ∃ s : Vec κ, s ⬝ᵥ s = 1 ∧ g = (s ⬝ᵥ g) • s := by
  classical
  by_cases h : g = 0
  · subst g
    let i : κ := Classical.arbitrary κ
    let s := (Pi.single i (1:ℝ) : Vec κ)
    refine ⟨s,?_,by simp⟩
    simp [s, dotProduct, Pi.single_apply]
  have hn : 0 < g ⬝ᵥ g := lt_of_le_of_ne (sq_nonneg g) (Ne.symm (mt dotProduct_self_eq_zero.mp h))
  let t := Real.sqrt (g ⬝ᵥ g)
  have ht : 0 < t := Real.sqrt_pos_of_pos hn
  have hg : g ⬝ᵥ g = t*t := (Real.mul_self_sqrt hn.le).symm
  refine ⟨t⁻¹ • g,?_,?_⟩
  · simp [smul_dotProduct,dotProduct_smul, hg,ht.ne']
  · rw [smul_dotProduct, smul_eq_mul, hg, ←mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul]

abbrev Label (ι κ : Type*) := Vec ι × (Vec ι × Vec κ)

/-- .                                                                                         -/
def Blue [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Vec κ) (i j : Option ι) (c : Bool)
    (M : Mat (Option ι)) (b : Label ι κ) : Prop :=
  b.2.2 = (s ⬝ᵥ b.2.2) • s ∧ Test M (extend b.1 0) (twist i j c (extend b.2.1 (s ⬝ᵥ b.2.2)))

def Red [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Vec κ) (i j : Option ι) (c : Bool)
    (M : Mat (Option ι)) (q : Label ι κ) : Prop :=
  ∃ t : ℝ, Test M (extend q.1 t) (twist i j c (extend q.2.1 (s ⬝ᵥ q.2.2)))

/-- .                                                                                     
                                                                                             -/
theorem flag_iff [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {q b : Label ι κ} (hcert : q.1 ⬝ᵥ q.1 ≤ q.2.1 ⬝ᵥ q.2.1)
    (hn : b.1 ⬝ᵥ b.1 = b.2.1 ⬝ᵥ b.2.1 + b.2.2 ⬝ᵥ b.2.2) (hx : b.1 ≠ 0) :
    b.1 ⬝ᵥ q.1 = b.2.1 ⬝ᵥ q.2.1 + b.2.2 ⬝ᵥ q.2.2 ↔
      ∃ s : Vec κ, s ⬝ᵥ s = 1 ∧ ∃ i j : Option ι, ∃ c : Bool, ∃ M : Mat (Option ι),
        Simple M ∧ Blue s i j c M b ∧ Red s i j c M q := by
  constructor
  · intro hi
    obtain ⟨s,hs,hg⟩ := exists_dir b.2.2
    have hqg := congrArg (fun k => k ⬝ᵥ q.2.2) hg
    have hgg := congrArg (fun k => k ⬝ᵥ b.2.2) hg
    simp only [smul_dotProduct,smul_eq_mul] at hqg hgg
    let rb := extend b.1 0
    let cb := extend b.2.1 (s ⬝ᵥ b.2.2)
    let t := Real.sqrt ((s ⬝ᵥ q.2.2)^2 + q.2.1 ⬝ᵥ q.2.1 - q.1 ⬝ᵥ q.1)
    have ht : t^2 = (s ⬝ᵥ q.2.2)^2 + q.2.1 ⬝ᵥ q.2.1 - q.1 ⬝ᵥ q.1 :=
      Real.sq_sqrt (by nlinarith [_root_.sq_nonneg (s ⬝ᵥ q.2.2)])
    have hb : rb ⬝ᵥ rb = cb ⬝ᵥ cb := by simp [rb, cb, hn, hgg,add_comm]
    have hb0 : rb ≠ 0 := fun h => hx (funext fun i => congrFun h (some i))
    have hc0 : cb ≠ 0 := fun h => hb0 <| dotProduct_self_eq_zero.1 (by simpa [h] using hb)
    obtain ⟨i,j,c,M,hM,hb',hq'⟩ := exists_pair hb0 hc0 hb
      (show extend q.1 t ⬝ᵥ extend q.1 t = extend q.2.1 (s ⬝ᵥ q.2.2) ⬝ᵥ _ by
        simp only [extend_dot]; nlinarith [ht])
      (show rb ⬝ᵥ extend q.1 t = cb ⬝ᵥ extend q.2.1 (s ⬝ᵥ q.2.2) by
        simp [rb, cb, hi, hqg, add_comm])
    exact ⟨s,hs,i,j,c,M,hM,⟨hg,hb'⟩,t,hq'⟩
  · rintro ⟨s,_,i,j,c,M,hM,⟨hg,hb⟩,t,hq⟩
    have hh := compatible_of_tests hM hb hq
    rw [twist_dot, extend_dot, extend_dot, zero_mul, zero_add] at hh
    have hh' := congrArg (fun k => k ⬝ᵥ q.2.2) hg
    rw [smul_dotProduct,smul_eq_mul] at hh'
    linarith

section Fibers

@[simp] lemma extend_zero : extend (0 : Vec ι) 0 = 0 := by ext k; cases k <;> rfl
lemma extend_add (x y : Vec ι) (t u : ℝ) :
    extend (x+y) (t+u) = extend x t + extend y u := by ext k; cases k <;> rfl
lemma extend_smul (a : ℝ) (x : Vec ι) (t : ℝ) :
    extend (a • x) (a * t) = a • extend x t := by ext k; cases k <;> rfl

private lemma twist_zero [DecidableEq ι] (i j : Option ι) (c : Bool) : twist i j c 0 = 0 := by
  ext k; by_cases h : c = true ∧ k = i <;> simp [twist,h]
private lemma twist_add [DecidableEq ι] (i j : Option ι) (c : Bool) (v w : Vec (Option ι)) :
    twist i j c (v+w) = twist i j c v + twist i j c w := by
  ext k; by_cases h : c = true ∧ k = i <;> simp [twist,h,add_comm]
private lemma test_add [Fintype ι] {M : Mat (Option ι)} {u v w z : Vec (Option ι)}
    (h : Test M u v) (h' : Test M w z) : Test M (u+w) (v+z) := by
  unfold Test at *
  rw [show u+w+(v+z) = (u+v)+(w+z) by abel, mulVec_add, h, h']
  abel

variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (s : Vec κ) (i j : Option ι) (c : Bool) (M : Mat (Option ι))

/-- .                                                                    -/
def redSpace : Submodule ℝ (Label ι κ) where
  carrier := {q | Red s i j c M q}
  zero_mem' := by use 0; simp [Test,twist_zero]
  add_mem' := by
    rintro q q' ⟨t,ht⟩ ⟨t',ht'⟩
    use t+t'
    simpa only [Prod.fst_add,Prod.snd_add, dotProduct_add,extend_add,twist_add]
      using! test_add ht ht'
  smul_mem' a q h := by
    obtain ⟨t,ht⟩ := h
    use a*t
    simpa only [Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_eq_mul,extend_smul,twist_smul]
      using! test_smul M ht a

/-- .                                                                     -/
def blueSpace : Submodule ℝ (Label ι κ) where
  carrier := {b | Blue s i j c M b}
  zero_mem' := by constructor <;> simp [Test,twist_zero]
  add_mem' := by
    rintro b b' ⟨hz,h⟩ ⟨hz',h'⟩
    constructor
    · change b.2.2+b'.2.2 = (s ⬝ᵥ (b.2.2+b'.2.2)) • s
      rw [dotProduct_add,add_smul,← hz,← hz']
    · simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, ← extend_add, add_zero,← twist_add]
        using! test_add h h'
  smul_mem' a b H := by
    obtain ⟨hz,h⟩ := H
    constructor
    · change a • b.2.2 = (s ⬝ᵥ (a • b.2.2)) • s
      rw [dotProduct_smul, smul_eq_mul, ← smul_smul, ← hz]
    · simpa only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, ← extend_smul,
        mul_zero,← twist_smul] using! test_smul M h a

/-- .                                                                                      
                            -/
theorem redSpace_rank (hm : Simple M) : Module.finrank ℝ (redSpace s i j c M) ≤
    Fintype.card ι + Fintype.card κ := by
  let U := redSpace s i j c M
  let π : U →ₗ[ℝ] Vec ι × Vec κ := (LinearMap.snd ℝ _ _).comp U.subtype
  have hp : Function.Injective π := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro q hq
    have hzero : q.val.2 = 0 := hq
    obtain ⟨t,ht⟩ := q.property
    have hnorm := compatible_of_tests hm ht ht
    rw [twist_dot, hzero] at hnorm
    simp only [Prod.fst_zero,Prod.snd_zero,dotProduct_zero,extend_zero,
      dotProduct_self_eq_zero] at hnorm
    apply Subtype.ext
    exact Prod.ext (funext fun l => congrFun hnorm (some l)) hzero
  simpa [Module.finrank_prod,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hp

/-- .                                                       -/
theorem blueSpace_rank (hm : Simple M) : Module.finrank ℝ (blueSpace s i j c M) ≤ Fintype.card ι := by
  let U := blueSpace s i j c M
  let π : U →ₗ[ℝ] Vec ι := (LinearMap.fst ℝ _ _).comp U.subtype
  have hp : Function.Injective π := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro b hb
    have hzero : b.val.1 = 0 := hb
    obtain ⟨hz,ht⟩ := b.property
    have hnorm := compatible_of_tests hm ht ht
    rw [twist_dot, hzero] at hnorm
    simp only [extend_zero,zero_dotProduct,eq_comm (a := (0 : ℝ)),dotProduct_self_eq_zero] at hnorm
    apply Subtype.ext
    refine Prod.ext hzero (Prod.ext (funext fun l => congrFun hnorm (some l)) ?_)
    change b.val.2.2 = 0
    simpa only [show s ⬝ᵥ b.val.2.2 = 0 from congrFun hnorm none,zero_smul] using hz
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hp

end Fibers
end
end Erdos1083.ZoneChart
