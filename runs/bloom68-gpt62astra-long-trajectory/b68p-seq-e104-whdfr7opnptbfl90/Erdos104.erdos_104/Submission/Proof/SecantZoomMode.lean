import Submission.Proof.SecantZoomAngle

/-! # A heavy common *point* from near-saturated affine/affine/vertical lists -/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Grid
variable (G : Grid)

theorem close_of_deficit {L : Lists} (ht : G.Trans L) (hw : 0 < L.W) {U : Finset Pt} (hu : G.support L ⊆ U)
    {e : ℝ} (he : 0 ≤ e) (sat : 12*(1-∑ u ∈ U, (G.full L u).W/L.W) ≤ e^2) : G.Close L e := by
  obtain ⟨ha,hb,hc⟩ := positive_lists hw
  obtain ⟨ps,qs,rs⟩ := G.probabilities ha hb hc hu
  have hp (u) : 0 ≤ G.P L u := by unfold P mass freq; positivity
  have hq (u) : 0 ≤ G.Q L u := by unfold Q mass freq; positivity
  have hr (u) : 0 ≤ G.R L u := by unfold R mass freq; positivity
  have v1 := variation hp hq hr (fun u (_ : u ∈ U) => G.cube_ratio ht u) ps.le qs.le rs.le
  have v2 := variation hq hr hp (fun u (_ : u ∈ U) => (G.cube_ratio ht u).trans (by ring)) qs.le rs.le ps.le
  intro f hf
  have bound {p q : Pt → ℝ} (v : (∑ u ∈ U, |p u-q u|)^2 ≤ e^2) :
      |(∑ u ∈ U, p u*f u) - ∑ u ∈ U, q u*f u| ≤ e := by
    rw [← sum_sub_distrib]; apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (sum_le_sum (g:=fun u => |p u-q u|) ?_) (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) he v)
    intro u _; rw [← sub_mul,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf u)
  have ab := integrate (S:=L.a ×ˢ L.b) (z:=G.ab) (fun _ hh => hu (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hh)))) f
  have ac := integrate (S:=L.a ×ˢ L.c) (z:=G.ac) (fun _ hh => hu (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hh)))) f
  have bc := integrate (S:=L.b ×ˢ L.c) (z:=G.bc) (fun _ hh => hu (mem_union_right _ (mem_image_of_mem _ hh))) f
  rw [ab,ac,bc]; exact ⟨bound (v1.trans sat),bound (v2.trans sat)⟩

def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
private theorem bit_abs (p : Prop) [Decidable p] : |bit p| ≤ 1 := by by_cases h : p <;> simp [bit,h]
private theorem bit_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : bit p ≤ bit q := by by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]

def Heavy (L K : Lists) (s : ℝ) := (1-s)*L.a.card ≤ K.a.card ∧ (1-s)*L.b.card ≤ K.b.card ∧ (1-s)*L.c.card ≤ K.c.card

theorem common_mode {L : Lists} (hw : 0 < L.W) (sec : Sector G.l L) (cl : G.Close L κ) :
    ∃ u : Pt, Heavy L (G.full L u) (20*κ) := by
  obtain ⟨ha,hb,hc⟩ := positive_lists hw
  let S := L.a ×ˢ L.b; have ns : S.Nonempty := ha.product hb
  let coll i := avg S (fun j => bit (G.X j=G.X i))
  let f (i j k : Pt) : ℝ := if G.X i=G.X j ∧ G.X j=G.X k then 0 else 1
  have lo := rank_lower S G.X; have hi := G.rank_upper ha hb hc cl sec
  have h : (1:ℝ) ≤ triple S f + avg S coll := by
    have h := triple_mono (S:=S) (f:=fun _ _ _ => 1) (g:=fun i j k => f i j k + bit (G.X j=G.X i)) (by
      intro i j k; dsimp [f,bit]; split_ifs <;> simp_all)
    simpa only [triple,avg_add,avg_const ns,coll] using h
  change triple S f ≤ _ at lo
  obtain ⟨i,_,hi'⟩ := avg_witness ns coll
  let x := G.X i
  have px : 1-9*κ ≤ avg S (fun j => bit (G.X j=x)) := by change 1-9*κ ≤ coll i; linarith
  let test (u : Pt) := bit (u.1=x)
  have cq := (abs_le.mp (cl test (fun _ => bit_abs _)).1).2
  change avg S (fun j => bit (G.X j=x)) - avg (L.a ×ˢ L.c) (fun p => bit (G.F.v p.2=x)) ≤ κ at cq
  rw [avg_prod L.a L.c] at cq
  rw [avg_const ha (avg L.c (fun j => bit (G.F.v j=x)))] at cq
  have eq : ∀ p ∈ S, G.X p=x → G.B p.2 x=G.A p.1 x := by
    obtain ⟨η,_,hm⟩ := sec; intro p hp e; rw [← e]; apply Eq.symm; apply sub_eq_zero.mp
    rw [G.factor (hm _ (mem_product.mp hp).1 _ (mem_product.mp hp).2).1]; ring
  have meet := px.trans (avg_mono (fun p hp => bit_mono (eq p hp)))
  change _ ≤ avg (L.a ×ˢ L.b) _ at meet; rw [avg_prod] at meet
  obtain ⟨a,_,hB⟩ := avg_witness ha (fun a => avg L.b (fun b => bit (G.B b x=G.A a x)))
  let y := G.A a x
  have byy : 1-9*κ ≤ avg L.b (fun b => bit (G.B b x=y)) := meet.trans hB
  have ayy : 1-18*κ ≤ avg L.a (fun a => bit (G.A a x=y)) := by
    have h (a b : ℂ) : bit (G.B b x=G.A a x) + bit (G.B b x=y) ≤ 1+bit (G.A a x=y) := by
      unfold bit; split_ifs <;> norm_num; grind
    have hh := avg_mono (S:=L.a) (fun a _ => avg_mono (S:=L.b) (fun b _ => h a b))
    simp only [avg_add,avg_const ha,avg_const hb] at hh; linarith
  have kr : 0 ≤ κ := by norm_num [κ]
  unfold bit at ayy byy cq px
  rw [avg_event] at ayy byy; rw [avg_event,avg_event] at cq; rw [avg_event] at px
  have non {A : Finset ℂ} (hh : A.Nonempty) : (0:ℝ) < A.card := by exact_mod_cast hh.card_pos
  refine ⟨(x,y),?_,?_,?_⟩
  · apply (le_div_iff₀ (non ha)).mp; exact (show 1-20*κ ≤ 1-18*κ by linarith).trans ayy
  · apply (le_div_iff₀ (non hb)).mp; exact (show 1-20*κ ≤ 1-9*κ by linarith).trans byy
  · apply (le_div_iff₀ (non hc)).mp; change _ ≤ freq L.c (fun c => G.F.v c=x); linarith
end Grid
end
end SecantZoom
