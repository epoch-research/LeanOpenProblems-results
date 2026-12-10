import Submission.Proof.VerticalCutSigns
import Submission.Proof.FiberSweepAlgebra
import Submission.Proof.MesoPackChart

/-! Cartesian pullbacks with a single positive common denominator.
Only the finite, nonpole values of a graph are incident. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Finset HamPartition FiberSweep
open scoped Classical
abbrev G := FiberSweep.Graph
abbrev P4 := Poly 4
abbrev xy := MesoPack.coord

def point (x y : ℂ) : V 4 := ![x.re,x.im,y.re,y.im]
def bounded (f : G) (D : ℕ) := f.num.natDegree ≤ D ∧ f.den.natDegree ≤ D

private theorem parts (p : Polynomial ℂ) : ∃ u v : PP,
    u.totalDegree ≤ p.natDegree ∧ v.totalDegree ≤ p.natDegree ∧
    ∀ x : ℂ, eval (xy x) u = (p.eval x).re ∧ eval (xy x) v = (p.eval x).im := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0,0,by simp,by simp,by simp⟩
  | MC p a _ _ ih =>
    obtain ⟨u,v,hu,hv,h⟩ := ih; refine ⟨u+C a.re,v+C a.im,?_,?_,?_⟩
    · exact (totalDegree_add ..).trans (by simpa only [totalDegree_C,Nat.max_zero,Polynomial.natDegree_add_C] using hu)
    · exact (totalDegree_add ..).trans (by simpa only [totalDegree_C,Nat.max_zero,Polynomial.natDegree_add_C] using hv)
    · intro x; simp [(h x).1,(h x).2]
  | MX p np ih =>
    obtain ⟨u,v,hu,hv,h⟩ := ih; refine ⟨u*X 0-v*X 1,u*X 1+v*X 0,?_,?_,?_⟩
    · rw [Polynomial.natDegree_mul_X np]; apply (totalDegree_sub ..).trans; apply max_le <;>
        apply (totalDegree_mul ..).trans <;> simp only [totalDegree_X] <;> omega
    · rw [Polynomial.natDegree_mul_X np]; apply (totalDegree_add ..).trans; apply max_le <;>
        apply (totalDegree_mul ..).trans <;> simp only [totalDegree_X] <;> omega
    · intro x; simp only [map_sub,map_mul,map_add,eval_X,(h x).1,(h x).2,Polynomial.eval_mul,Polynomial.eval_X,Complex.mul_re,Complex.mul_im]; exact ⟨rfl,rfl⟩

/-- Coordinate numerators and one *positive* multiplier at every nonpole. -/
theorem graph_coords (f : G) {D : ℕ} (hd : bounded f D) : ∃ (h : PP) (a : Fin 4 → PP),
    h.totalDegree ≤ 2*D+1 ∧ (∀ j, (a j).totalDegree ≤ 2*D+1) ∧ ∀ x, f.den.eval x ≠ 0 →
    0 < eval (xy x) h ∧ ∀ j, eval (xy x) (a j) = eval (xy x) h * point x (f.val x) j := by
  obtain ⟨u,v,du,dv,evn⟩ := parts f.num; obtain ⟨s,t,ds,dt,evd⟩ := parts f.den
  let h := s*s+t*t; let r := u*s+v*t; let i := v*s-u*t
  have mult {a b : PP} (H : a.totalDegree≤D) (K : b.totalDegree≤D) : (a*b).totalDegree≤2*D := (totalDegree_mul ..).trans (by omega)
  have ds' := ds.trans hd.2; have dt' := dt.trans hd.2; have du' := du.trans hd.1; have dv' := dv.trans hd.1
  have dh : h.totalDegree ≤ 2*D := (totalDegree_add ..).trans (max_le (mult ds' ds') (mult dt' dt'))
  have dr : r.totalDegree ≤ 2*D := (totalDegree_add ..).trans (max_le (mult du' ds') (mult dv' dt'))
  have di : i.totalDegree ≤ 2*D := (totalDegree_sub ..).trans (max_le (mult dv' ds') (mult du' dt'))
  refine ⟨h,![h*X 0,h*X 1,r,i],by omega,?_,?_⟩
  · intro j; fin_cases j
    · exact (totalDegree_mul ..).trans (by simp only [totalDegree_X]; omega)
    · exact (totalDegree_mul ..).trans (by simp only [totalDegree_X]; omega)
    · exact Nat.le_succ_of_le dr
    · exact Nat.le_succ_of_le di
  · intro x hn; have de : eval (xy x) h = Complex.normSq (f.den.eval x) := by simp [h,evd,Complex.normSq_apply]
    have dp : 0 < eval (xy x) h := de ▸ Complex.normSq_pos.mpr hn
    refine ⟨dp,?_⟩; intro j; fin_cases j
    · simp [xy,MesoPack.coord,point]
    · simp [xy,MesoPack.coord,point]
    · change eval (xy x) r = eval (xy x) h * (f.num.eval x/f.den.eval x).re
      simp only [r,map_add,map_mul,(evn x).1,(evn x).2,(evd x).1,(evd x).2,de,Complex.div_re]; field_simp [(Complex.normSq_pos.mpr hn).ne']
    · change eval (xy x) i = eval (xy x) h * (f.num.eval x/f.den.eval x).im
      simp only [i,map_sub,map_mul,(evn x).1,(evn x).2,(evd x).1,(evd x).2,de,Complex.div_im]; field_simp [(Complex.normSq_pos.mpr hn).ne']

/-- The multiplier is `h^deg`, NOT one independent multiplier per variable. -/
theorem graph_pull (f : G) {D : ℕ} (hd : bounded f D) (p : P4) : ∃ N : PP,
    N.totalDegree ≤ (2*D+1)*p.totalDegree ∧ ∀ x, f.den.eval x ≠ 0 →
    ∃ c > (0:ℝ), eval (xy x) N = c*eval (point x (f.val x)) p := by
  obtain ⟨h,a,dh,da,read⟩ := graph_coords f hd
  let weight (s : Fin 4 →₀ ℕ) := ∑ j, s j
  have le {s : Fin 4 →₀ ℕ} (hs : s ∈ p.support) : weight s ≤ p.totalDegree := by
    simpa only [weight,Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)] using MvPolynomial.le_totalDegree hs
  let N := ∑ s ∈ p.support, C (p.coeff s) * (∏ j, a j ^ s j) * h ^ (p.totalDegree-weight s)
  refine ⟨N,totalDegree_finsetSum_le fun s hs ↦ ?_,?_⟩
  · have d₁ := (totalDegree_finsetProd univ (fun j ↦ a j^s j)).trans (sum_le_sum (fun j _ ↦ (totalDegree_pow ..).trans (Nat.mul_le_mul_left (s j) (da j))))
    rw [←sum_mul] at d₁
    have d₂ := (totalDegree_pow h (p.totalDegree-weight s)).trans (Nat.mul_le_mul_left _ dh)
    have d₃ := totalDegree_mul (C (p.coeff s)) (∏ j, a j^s j); rw [totalDegree_C,zero_add] at d₃
    apply (totalDegree_mul ..).trans ((Nat.add_le_add (d₃.trans d₁) d₂).trans_eq ?_)
    change weight s * _ + _ * _ = _; rw [←Nat.add_mul,Nat.add_sub_of_le (le hs),Nat.mul_comm]
  · intro x hx; obtain ⟨pos,vals⟩ := read x hx
    refine ⟨(eval (xy x) h)^p.totalDegree,pow_pos pos _,?_⟩
    rw [show eval (xy x) N = _ from map_sum ..,eval_eq' (point x (f.val x)) p,mul_sum]; apply sum_congr rfl; intro s hs
    simp only [map_mul,map_pow,map_prod,eval_C,vals,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [show (eval (xy x) h)^p.totalDegree = (eval (xy x) h)^(weight s)*(eval (xy x) h)^(p.totalDegree-weight s) by rw [←pow_add,Nat.add_sub_of_le (le hs)]]
    dsimp only [weight]; ring

/-- A single occupied word is charged once per graph. Includes the base
word in the SAME planar count as the sign tests pulled down from ℝ⁴. -/
theorem graph_visits {k m : ℕ} {I : Type*} [Fintype I] (f : G) {D : ℕ} (hd : bounded f D)
    (q : Fin k → PP) (p : Fin m → P4) (x : I → ℂ) (defined : ∀ i, f.den.eval (x i)≠0)
    (base : ∀ i, eval (xy (x i)) (wall q)≠0) (fine : ∀ i, eval (point (x i) (f.val (x i))) (wall p)≠0)
    (inj : Function.Injective (fun i ↦ (code q (xy (x i)),code p (point (x i) (f.val (x i)))))) :
    Fintype.card I ≤ (2*(PacketBlock.cost q+(2*D+1)*PacketBlock.cost p+4)+1)^2 := by
  choose N deg rule using fun j ↦ graph_pull f hd (p j)
  let cuts := Sum.elim q N
  choose c cp eq using fun (j : Fin m) (i : I) ↦ rule j (x i) (defined i)
  have b := PacketBlock.strict_count cuts (fun i ↦ xy (x i)) (fun i j ↦ by
    cases j with
    | inl j => exact (eval_wall_ne_zero ..).mp (base i) j
    | inr j => exact (eq j i) ▸ mul_ne_zero (cp j i).ne' ((eval_wall_ne_zero ..).mp (fine i) j)) (fun i l h ↦ by
      apply inj; apply Prod.ext
      · exact funext fun j ↦ congrFun h (.inl j)
      · funext j; apply decide_eq_decide.mpr; have := decide_eq_decide.mp (congrFun h (.inr j)); simpa only [cuts,Sum.elim_inr,eq,mul_pos_iff_of_pos_left (cp j i),mul_pos_iff_of_pos_left (cp j l)] using this)
  have bill : PacketBlock.cost cuts ≤ PacketBlock.cost q+(2*D+1)*PacketBlock.cost p := by
    simp only [cuts,PacketBlock.cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum]; exact Nat.add_le_add_left (sum_le_sum fun j _ ↦ deg j) _
  simp only [Fintype.card_fin] at b; exact b.trans (Nat.pow_le_pow_left (by omega) _)

end
end Research104.VerticalCut
