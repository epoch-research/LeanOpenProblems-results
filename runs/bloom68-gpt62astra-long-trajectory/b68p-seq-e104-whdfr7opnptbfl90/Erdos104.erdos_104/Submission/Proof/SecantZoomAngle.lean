import Submission.Proof.SecantZoomSector
import Submission.Proof.SecantZoomLaws

/-! # A collision-safe spatial-rank test for two moving complex lines
We test the intersection laws in dual form. An independent AB intersection
supplies the second rank direction; swapping two independent B lines at the
same abscissa annihilates the antisymmetric kernel exactly.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical

def cosine (x u v : ℂ) := inner ℝ (dir (x-u)) (dir (x-v))

theorem triangle (x y z : ℂ) : (if x=y ∧ y=z then (0:ℝ) else 1) ≤ cosine x y z + cosine y z x + cosine z x y := by
  rcases eq_or_ne x y with rfl|hxy
  · rcases eq_or_ne x z with rfl|hxz
    · simp [cosine]
    · simp [cosine,hxz,norm_dir (sub_ne_zero.mpr hxz.symm)]
  rcases eq_or_ne y z with rfl|hyz
  · simp [cosine,hxy,norm_dir (sub_ne_zero.mpr hxy)]
  rcases eq_or_ne z x with rfl|hzx
  · simp [cosine,norm_dir (sub_ne_zero.mpr hxy.symm),hxy]
  let a := ‖y-z‖; let b := ‖z-x‖; let c := ‖x-y‖
  have ap : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have bp : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have cp : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have side (u v w : ℂ) : ‖u-v‖ ≤ ‖v-w‖+‖w-u‖ := by rw [add_comm,norm_sub_rev v w,norm_sub_rev w u]; simpa only [dist_eq_norm] using dist_triangle u w v
  have e (u v w : ℂ) (hu : u ≠ v) (hw : w ≠ u) :
      2*‖u-v‖*‖w-u‖*cosine u v w = ‖u-v‖^2+‖w-u‖^2-‖v-w‖^2 := by
    rw [cosine,dir,dir,real_inner_smul_left,real_inner_smul_right,norm_sub_rev w u]
    have h := norm_sub_sq_real (u-v) (u-w); rw [show u-v-(u-w)=w-v by ring,norm_sub_rev w v] at h
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu),norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm)]; linarith
  have ex : 2*c*b*cosine x y z = c^2+b^2-a^2 := e x y z hxy hzx
  have ey : 2*a*c*cosine y z x = a^2+c^2-b^2 := e y z x hyz hxy
  have ez : 2*b*a*cosine z x y = b^2+a^2-c^2 := e z x y hzx hyz
  have tr : 0 ≤ (b+c-a)*(c+a-b)*(a+b-c) := mul_nonneg (mul_nonneg (sub_nonneg.mpr (side y z x)) (sub_nonneg.mpr (side z x y))) (sub_nonneg.mpr (side x y z))
  simp only [hxy,false_and,if_false]
  apply le_of_mul_le_mul_right (a:=2*a*b*c) _ (by positivity)
  nlinarith only [tr,congrArg (a*·) ex,congrArg (b*·) ey,congrArg (c*·) ez]

variable {I : Type*}
def triple (S : Finset I) (f : I → I → I → ℝ) := avg S (fun i => avg S (fun j => avg S (f i j)))
theorem triple_cycle (S : Finset I) (f : I → I → I → ℝ) : triple S f = triple S (fun i j k => f j k i) := by
  unfold triple
  calc _ = avg S (fun i => avg S (fun k => avg S (fun j => f i j k))) := avg_congr fun i _ => avg_swap S S (f i)
       _ = _ := avg_swap ..

theorem triple_add (S : Finset I) (f g : I → I → I → ℝ) : triple S (fun i j k => f i j k + g i j k) = triple S f + triple S g := by simp only [triple,avg_add]
theorem triple_mono {S : Finset I} {f g : I → I → I → ℝ} (h : ∀ i j k, f i j k ≤ g i j k) : triple S f ≤ triple S g :=
  avg_mono fun i _ => avg_mono fun j _ => avg_mono fun k _ => h i j k

/-- Three independent samples, with replacement. LHS is one minus the
constant-triple probability (including repeated abscissas from distinct labels). -/
theorem rank_lower (S : Finset I) (x : I → ℂ) : triple S (fun i j k => if x i=x j ∧ x j=x k then 0 else 1) ≤
    3*triple S (fun i j k => cosine (x i) (x j) (x k)) := by
  let f i j k := cosine (x i) (x j) (x k)
  have h := triple_mono (S:=S) (fun i j k => triangle (x i) (x j) (x k))
  rw [triple_add,triple_add,← triple_cycle S f,← triple_cycle S (fun i j k => f j k i),← triple_cycle S f] at h
  linarith

/-- Vector form of the same collision-safe test, for clients using spatial ranks. -/
def spatialRank (S : Finset I) (x : I → ℂ) (v : ℂ) := (S.card:ℝ)⁻¹ • ∑ i ∈ S, dir (v-x i)

theorem rank_energy (S : Finset I) (x : I → ℂ) : (avg S fun i => ‖spatialRank S x (x i)‖^2) =
    triple S (fun i j k => cosine (x i) (x j) (x k)) := by
  apply avg_congr; intro i _
  rw [← real_inner_self_eq_norm_sq]; simp only [spatialRank,real_inner_smul_left,sum_inner,
    real_inner_smul_right,inner_sum,cosine,avg,← mul_sum,← sum_div]; ring_nf; rw [sum_comm]

private theorem dot_rot {η : ℂ} (hu : ‖η‖=1) (a b : ℂ) : inner ℝ (η*a) (η*b) = inner ℝ a b := by
  have h := norm_sub_sq_real (η*a) (η*b); rw [← mul_sub] at h; simp only [norm_mul,hu,one_mul,norm_sub_sq_real] at h; linarith

namespace Grid
variable (G : Grid)
/-- Bounded-test comparison of normalized physical-label pair-intersection laws. -/
def Close (L : Lists) (e : ℝ) : Prop := ∀ f : Pt → ℝ, (∀ u, |f u| ≤ 1) →
  |avg (L.a ×ˢ L.b) (fun p => f (G.ab p)) - avg (L.a ×ˢ L.c) (fun p => f (G.ac p))| ≤ e ∧
  |avg (L.a ×ˢ L.c) (fun p => f (G.ac p)) - avg (L.b ×ˢ L.c) (fun p => f (G.bc p))| ≤ e

theorem rank_upper {L : Lists} (ha : L.a.Nonempty) (hb : L.b.Nonempty) (hc : L.c.Nonempty)
    {e : ℝ} (cl : G.Close L e) (hs : Sector G.l L) :
    triple (L.a ×ˢ L.b) (fun i j k => cosine (G.X i) (G.X j) (G.X k)) ≤ κ+2*e := by
  let S := L.a ×ˢ L.b
  have ns : S.Nonempty := ha.product hb
  obtain ⟨η,hu,hη⟩ := hs
  let f (u : Pt) := avg S (fun k => avg L.b (fun b => inner ℝ (dir (u.2-G.B b u.1)) (η*dir (u.1-G.X k))))
  have fb u : |f u| ≤ 1 := by
    apply avg_bound ns; intro k _; apply avg_bound hb; intro b _
    apply (abs_real_inner_le_norm ..).trans; rw [norm_mul,hu,one_mul]; exact mul_le_one₀ (norm_dir_le _) (norm_nonneg _) (norm_dir_le _)
  have zero (x : ℂ) (v : ℂ) : avg L.b (fun b => avg L.b (fun c => inner ℝ (dir (G.B b x-G.B c x)) v)) = 0 := by
    let g b c := inner ℝ (dir (G.B b x-G.B c x)) v
    have eq (b c) : g c b = -g b c := by unfold g; rw [← neg_sub (G.B b x) (G.B c x),dir_neg,inner_neg_left]
    have h := (avg_swap L.b L.b g).trans (avg_congr fun b _ => avg_congr (fun c _ => eq b c))
    simp only [avg_neg] at h; change avg L.b (fun b => avg L.b (g b)) = 0; linarith
  have rb : avg (L.b ×ˢ L.c) (fun p => f (G.bc p)) = 0 := by
    rw [avg_prod,avg_swap]; apply (avg_congr (g:=fun _ => 0) ?_).trans (avg_const hc _)
    intro c _; dsimp only [f,bc]; rw [avg_swap]; simpa only [zero] using avg_const ns 0
  have qab := (abs_le.mp (cl f fb).2).2; rw [rb,sub_zero] at qab
  let rank (x : ℂ) := avg S (fun j => avg S (fun k => cosine x (G.X j) (G.X k)))
  have rankb (u : Pt) : |rank u.1| ≤ 1 := by
    apply avg_bound ns; intro j _; apply avg_bound ns; intro k _; apply (abs_real_inner_le_norm ..).trans
    exact mul_le_one₀ (norm_dir_le _) (norm_nonneg _) (norm_dir_le _)
  have abslope (x : ℂ) (p : Pt) (hp : p ∈ S) (k : Pt) : cosine x (G.X p) (G.X k) ≤
      inner ℝ (dir (G.A p.1 x - G.B p.2 x)) (η*dir (x-G.X k)) + κ := by
    obtain ⟨ne,dist⟩ := hη _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
    let d := dir (G.l.s p.1-G.l.t p.2); let v := dir (x-G.X p); let w := dir (x-G.X k)
    rw [G.factor ne,dir_mul]; change inner ℝ v w ≤ inner ℝ (d*v) (η*w) + κ
    rw [← dot_rot hu v w]; have h := real_inner_le_norm (η*v-d*v) (η*w)
    rw [inner_sub_left,← sub_mul,norm_mul,norm_mul,hu,one_mul,norm_sub_rev] at h
    have nn : ‖d-η‖*‖v‖ ≤ κ := (mul_le_of_le_one_right (norm_nonneg _) (norm_dir_le _)).trans dist
    linarith only [h,(mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_dir_le (x-G.X k))).trans nn]
  have qr (x : ℂ) : rank x ≤ avg L.a (fun a => f (x,G.A a x)) + κ := by
    apply (avg_mono (S:=S) (fun p hp => avg_mono (S:=S) (fun k _ => abslope x p hp k))).trans_eq
    simp only [avg_add,avg_const ns]; rw [avg_prod]; congr 1
    apply avg_congr; intro a _; exact avg_swap ..
  have cr : avg L.c (fun c => rank (G.F.v c)) ≤ avg (L.a ×ˢ L.c) (fun p => f (G.ac p)) + κ := by
    rw [avg_prod,avg_swap L.a]; simpa only [avg_add,avg_const hc,ac] using avg_mono (S:=L.c) (fun c _ => qr (G.F.v c))
  have r := (abs_le.mp (cl (fun u => rank u.1) rankb).1).2
  change triple S _ - avg (L.a ×ˢ L.c) (fun p => rank (G.F.v p.2)) ≤ e at r
  rw [avg_prod] at r; dsimp only [Prod.snd,ab] at r; rw [avg_const ha] at r; linarith

end Grid
end
end SecantZoom
