import Submission.W.Charge
import Submission.W.Side
import Submission.W.Mesh
import Submission.W.Win

noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace GrowthAux
open Finset

/-- Sum a common estimate over the nonempty classes of a labeling. -/
lemma sum_classes {β : Type} [DecidableEq β] {Z : System} (hz : Z.Nonempty)
    (g : Edge → β) {J : ℕ} (hb : (Z.image g).card ≤ J) {w t : ℝ} (hw : 0 ≤ w)
    (h : ∀ c, ∀ F : System, F ⊆ Z → F.Nonempty → (∀ e ∈ F, g e = c) → w * F.card ≤ t) :
    w * Z.card ≤ J * t := by
  have hf (c) (hc : c ∈ Z.image g) : w * (Z.filter fun e => g e = c).card ≤ t := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    exact h _ _ (filter_subset _ _) ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      (fun _ hd => (mem_filter.mp hd).2)
  have ht : 0 ≤ t := by
    obtain ⟨c,hc⟩ := hz.image g
    exact (mul_nonneg hw (Nat.cast_nonneg _)).trans (hf c hc)
  rw [card_eq_sum_card_image g Z, Nat.cast_sum, mul_sum]
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) ht

/-- For one occupied cell, group its assigned marks by the child containing
   each mark. The child whose mass is subtracted can be chosen independently. -/
lemma cell {D L k m : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ L) (hscale : 1 ≤ 10*D*L)
    (hk : 0 < k) (hM : 2*k ≤ m) {n : Net D} {E : System} (hn : Marks n E)
    {J : ℕ} (hJ : 1 ≤ J) (T : Tree J) (i : ℕ) (x : Pt)
    {Z : System} (hz : Z.Nonempty) (hzE : Z ⊆ E) (hx : ∀ e ∈ Z, n.p e ∈ T.atPt i x)
    (h : ∀ e ∈ Z, ∃ r : ℝ, 0 < r ∧ hits n E e r ≤ k^2 ∧ m^2 ≤ hits n E e (L*r) ∧
      Fits T i (n.p e) r (10*D*L)) :
    m/(100*k*J) * Z.card ≤ k*m ∧ 2*(k*m) ≤ mass n.P n.x (T.atPt i x) ∧
    ∀ y ∈ T.atPt i x, m/(100*k*J) * Z.card ≤
      mass n.P n.x (T.atPt i x) - mass n.P n.x (T.atPt (i+1) y) := by
  classical
  have hm : 0 < m := by linarith only [hk, hM]
  let S := T.atPt i x
  have sub (y : Pt) (hy : y ∈ S) : T.atPt (i+1) y ⊆ S :=
    (T.sub i y).trans (T.part i x y hy).subset
  have good (e : Edge) (he : e ∈ Z) : ∃ r : ℝ,
      0 < r ∧ hits n E e r ≤ k^2 ∧ m^2 ≤ hits n E e (L*r) ∧
      Metric.closedBall (n.p e) (10*D*L*r) ⊆ S ∧
      ∀ y ∈ S, ∀ a ∈ T.atPt (i+1) y, ∀ b ∈ T.atPt (i+1) y, 10*D*L*dist a b ≤ r := by
    obtain ⟨r, hr, hlo, hhi, hball, hdiam⟩ := h e he
    rw [T.part i x _ (hx e he)] at hball hdiam
    refine ⟨r, hr, hlo, hhi, hball, fun y hy a ha b hb => ?_⟩
    exact hdiam a (sub y hy ha) b (by rwa [T.part (i+1) y a ha])
  let child := fun e : Edge => T.atPt (i+1) (n.p e)
  have hb : (Z.image child).card ≤ J := by
    have hb' := T.bound i x (Z.image n.p) (by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact hx e he)
    rw [image_image] at hb'
    exact hb'
  have small {U : Set Pt} {F : System} (hF : F ⊆ Z) (hf : F.Nonempty)
      (hu : ∀ e ∈ F, child e = U) : (F.card : ℝ) ≤ k^2 := by
    obtain ⟨e, he⟩ := hf
    obtain ⟨r, -, hlo, -, -, hdiam⟩ := good e (hF he)
    refine le_trans ?_ hlo
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro d hd'
    refine mem_cut.mpr ⟨hzE (hF hd'), Metric.mem_closedBall.mpr ?_⟩
    have hmem : n.p d ∈ child e := by
      rw [hu e he, ← hu d hd']
      exact T.mem _ _
    exact (le_mul_of_one_le_left dist_nonneg hscale).trans
      (hdiam _ (hx e (hF he)) _ hmem _ (T.mem _ _))
  have combine (t : ℝ) (ht : ∀ U, ∀ F : System, F ⊆ Z → F.Nonempty →
      (∀ e ∈ F, child e = U) → m * F.card ≤ 100*k*t) : m/(100*k*J) * Z.card ≤ t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (sum_classes hz child hb hm.le ht).trans_eq (by ring)
  refine ⟨combine _ ?_, ?_, fun y hy => combine _ ?_⟩
  · intro U F hF hf hu
    calc
      m * F.card ≤ m * k^2 := mul_le_mul_of_nonneg_left (small hF hf hu) hm.le
      _ ≤ 100*k*(k*m) := by nlinarith only [show 0 ≤ m*k^2 by positivity]
  · obtain ⟨e, he⟩ := hz
    obtain ⟨r, hr, -, hhi, hball, -⟩ := good e he
    have hi : Metric.closedBall (n.p e) (L*r) ⊆ S := by
      refine (Metric.closedBall_subset_closedBall ?_).trans hball
      rw [mul_assoc (10*D)]
      exact le_mul_of_one_le_left (by positivity) (by linarith only [hd])
    calc
      2*(k*m) ≤ m^2 := by rw [← mul_assoc, pow_two]; exact mul_le_mul_of_nonneg_right hM hm.le
      _ ≤ hits n E e (L*r) := hhi
      _ ≤ mass E n.p S := by
        refine Nat.cast_le.mpr (card_le_card ?_)
        intro d hd'
        obtain ⟨hd', hp⟩ := mem_cut.mp hd'
        exact mem_cut.mpr ⟨hd', hi hp⟩
      _ ≤ mass n.P n.x S := SideAux.marks_le hn S
  · intro U F hF hf hu
    rw [← Set.inter_eq_self_of_subset_right (sub y hy)]
    refine side hd hl hk hM hn (hF.trans hzE) hf (fun e he => hx e (hF he))
      (small hF hf hu) ?_
    intro e he
    obtain ⟨r, hr, hlo, hhi, hball, hdiam⟩ := good e (hF he)
    exact ⟨r, hr, hlo, hhi, hball, hdiam y hy⟩

end GrowthAux

open GrowthAux Finset in
theorem growth {D L : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ L) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {n : Net D} {E : System}, Marks n E → ∀ {k m : ℝ}, 0 < k → 2*k ≤ m →
      (bad n E L k m).card * m ≤ B * k * n.P.card := by
  classical
  have hscale : 1 ≤ 10*D*L := one_le_mul_of_one_le_of_one_le (by linarith only [hd]) hl
  obtain ⟨J, I, hJ, cover⟩ := mesh _ hscale
  refine ⟨max 1 ((100 : ℝ)*J*I), le_max_left _ _, ?_⟩
  intro n E hn k m hk hM
  have hm : 0 < m := by linarith only [hk, hM]
  let Z := bad n E L k m
  change (Z.card : ℝ) * m ≤ _
  by_cases hz : Z.Nonempty
  · have pick (e : Edge) (he : e ∈ Z) : ∃ r : ℝ,
        0 < r ∧ hits n E e r ≤ k^2 ∧ m^2 ≤ hits n E e (L*r) := (mem_filter.mp he).2
    choose! r hr hlo hhi using pick
    obtain ⟨e₀, he₀, hmax⟩ := Z.exists_max_image r hz
    obtain ⟨T, hT⟩ := cover (r e₀) (hr e₀ he₀)
    have fit (e : Edge) (he : e ∈ Z) := hT (n.p e) (r e) (hr e he) (hmax e he)
    have : Nonempty (Fin I) := ⟨(fit e₀ he₀).choose⟩
    choose! c f hfit using fit
    have hw : 0 < m/(100*k*J) := by positivity
    have hcol : (Z.image c).card ≤ I := by simpa using (Z.image c).card_le_univ
    have hsum : m/(100*k*J) * Z.card ≤ (I : ℝ) * n.P.card := by
      refine sum_classes hz c hcol hw.le ?_
      intro d a ha _ hc
      refine charge (T d) a n.p f n.P n.x hw (show 0 < k*m by positivity) ?_
      intro i x hne
      have info (e : Edge) (he : e ∈ assigned (T d) a n.p f i x) :
          e ∈ a ∧ f e = i ∧ n.p e ∈ (T d).atPt i x := mem_filter.mp he
      refine cell hd hl hscale hk hM hn hJ (T d) i x hne
        (fun e he => (mem_filter.mp (ha (info e he).1)).1) (fun e he => (info e he).2.2) ?_
      intro e he
      obtain ⟨hae, hi, -⟩ := info e he
      have heZ := ha hae
      refine ⟨r e, hr e heZ, hlo e heZ, hhi e heZ, ?_⟩
      simpa only [hc e hae, hi] using hfit e heZ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hsum
    calc
      (Z.card : ℝ)*m = m*Z.card := mul_comm _ _
      _ ≤ _ := hsum
      _ = (100 : ℝ)*J*I*k*n.P.card := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rw [not_nonempty_iff_eq_empty.mp hz, card_empty, Nat.cast_zero, zero_mul]
    positivity
end Erdos104.W
