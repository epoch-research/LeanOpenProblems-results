import Submission.W.Tame
import Submission.W.Center

/-! At a prescribed population scale we can find two separated marked centers
with neighborhoods of controlled size, at all fixed magnifications. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M Finset Metric

private lemma radius {D : ℝ} {n : Net D} {G : System} (h : Marks n G)
    {M : ℕ} (hm : 2 ≤ M) (hb : M ≤ G.card) {e : Edge} (he : e ∈ G) :
    ∃ f ∈ G, let r := dist (n.p e) (n.p f);
              0 < r ∧ hits n G e (r/2) ≤ M ∧ M ≤ hits n G e r := by
  classical
  let d := fun g => dist (n.p e) (n.p g)
  let J := fun r => cut G n.p (closedBall (n.p e) r)
  let S := G.filter fun g => M ≤ (J (d g)).card
  have subs (r : ℝ) : J r ⊆ G := fun i hi => (mem_cut.mp hi).1
  have mem (r : ℝ) (g : Edge) : g ∈ J r ↔ g ∈ G ∧ d g ≤ r := by
    simp [J, d, dist_comm (n.p e)]
  obtain ⟨g,hg,hmax⟩ := exists_max_image G d ⟨e,he⟩
  have hs : S.Nonempty := ⟨g,mem_filter.mpr ⟨hg,hb.trans <| card_le_card <| fun i hi =>
    (mem _ _).mpr ⟨hi,hmax _ hi⟩⟩⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image S d hs
  obtain ⟨hf',hJ⟩ := mem_filter.mp hf
  have hp : 0 < d f := by
    by_contra! hd
    have hsmall : J (d f) ⊆ {e} := by
      intro i hi
      obtain ⟨hi,hdi⟩ := (mem _ _).mp hi
      exact mem_singleton.mpr <| h.unique hi he (dist_le_zero.mp (hdi.trans hd)).symm
    have := hm.trans (hJ.trans (card_le_card hsmall))
    simp at this
  refine ⟨f,hf',hp,?_,Nat.cast_le.mpr hJ⟩
  apply Nat.cast_le.mpr
  change (J (d f/2)).card ≤ M
  by_contra! HL
  obtain ⟨t,ht,htm⟩ := exists_max_image _ d (card_pos.mp ((Nat.zero_le M).trans_lt HL))
  have ht' : t ∈ S := mem_filter.mpr ⟨subs _ ht, HL.le.trans <| card_le_card <|
    fun i hi => (mem _ _).mpr ⟨subs _ hi,htm _ hi⟩⟩
  linarith only [hp,hmin t ht',(mem _ _).mp ht |>.2]

theorem window {D B : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) : ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧
    ∀ {n : Net D} {E : System}, Marks n E → ∀ C : Pair → ℝ, (∀ t ∈ n.P, 1 ≤ C t) →
      (∑ t ∈ n.P, C t) ≤ B * E.card → ∀ k : ℕ, 2 ≤ k → 2*k^2 ≤ E.card →
      Nonempty (Window n E C k A) := by
  obtain ⟨H,hH,hh⟩ := tame hd hb
  have hB : 1 ≤ 32*B := by linarith
  refine ⟨fun i => 32*B*H i,fun i => one_le_mul_of_one_le_of_one_le hB (hH i),?_⟩
  intro n E hn C hc hsum k hk hM
  have hP : (n.P.card:ℝ) ≤ B * E.card := le_trans (show _ ≤ ∑ t ∈ n.P, C t by
    simpa using sum_le_sum hc) hsum
  obtain ⟨G,hs,hg,ok⟩ := hh hn hP k (by positivity)
  have hG : k^2 ≤ G.card := by
    have hx : E.card ≤ 2*G.card := by exact_mod_cast hg
    omega
  have hk' : 2 ≤ k^2 := hk.trans (Nat.le_self_pow (by decide) _)
  have hG' := card_pos.mp ((show 0 < 2 by decide).trans_le (hk'.trans hG))
  obtain ⟨e,he,ce⟩ := center G n.p n.P n.x C (fun _ ht => zero_le_one.trans (hc _ ht)) hG'
  obtain ⟨f,hf,hr,hl,hu⟩ := radius (hn.sub hs) hk' hG he
  let r := dist (n.p e) (n.p f)
  have hd' (s : ℝ) (hp : 0 < s) : price n.P n.x C (closedBall (n.p e) s) ≤ 32*B*hits n G e s := by
    refine le_of_mul_le_mul_left ((ce s hp).trans ?_) (Nat.cast_pos.mpr (card_pos.mpr hG'))
    have hx : 16*(∑ t ∈ n.P, C t) ≤ (G.card:ℝ)*(32*B) := by
      linarith only [hsum, mul_le_mul_of_nonneg_left hg (zero_le_one.trans hb)]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)
  have sub (s : ℝ) : hits n G e s ≤ hits n E e s :=
    Nat.cast_le.mpr <| card_le_card <| fun _ ha =>
      mem_cut.mpr ⟨hs (mem_cut.mp ha).1,(mem_cut.mp ha).2⟩
  have small : hits n E e (r/2) ≤ 32*B*k^2 := calc
    _ ≤ mass n.P n.x _ := SideAux.marks_le hn _
    _ ≤ price n.P n.x C _ := by
      unfold price mass; simpa using sum_le_sum (s := cut n.P n.x (closedBall (n.p e) (r/2)))
        (f := fun _ => (1:ℝ)) (g := C) (fun t ht => hc _ (mem_cut.mp ht).1)
    _ ≤ _ := (hd' _ (half_pos hr)).trans <| mul_le_mul_of_nonneg_left
      (by simpa using hl) (by positivity)
  have large (a : Edge) (h : dist (n.p e) (n.p a) ≤ r) : (k:ℝ)^2 ≤ hits n E a (2*r) := by
    have h1 : hits n E e r ≤ hits n E a (2*r) := by
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro i hi
      obtain ⟨hi,hh⟩ := mem_cut.mp hi
      exact mem_cut.mpr ⟨hi,mem_closedBall.mpr (by linarith [mem_closedBall.mp hh, dist_triangle (n.p i) (n.p e) (n.p a)])⟩
    simpa using hu.trans ((sub r).trans h1)
  refine ⟨e,f,hs he,hs hf,r,hr,rfl,?_,?_⟩
  · intro j hj
    have hx (a : Edge) (ha : a ∈ G) (h : dist (n.p e) (n.p a) ≤ r) :
        (k:ℝ)^2 ≤ 32*B*H j * hits n E a (r/j) :=
      ((ok a ha r hr j hj).2 (large a h)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans (hH j)) hB) (Nat.cast_nonneg _))
    exact ⟨hx e he (by rw [dist_self];exact hr.le),hx f hf le_rfl⟩
  intro j hj
  refine (hd' _ (mul_pos (Nat.cast_pos.mpr hj) hr)).trans ?_
  rw [mul_assoc (32*B)]
  exact mul_le_mul_of_nonneg_left ((sub _).trans ((ok e he r hr j hj).1 small)) (by positivity)
end Erdos104.W
