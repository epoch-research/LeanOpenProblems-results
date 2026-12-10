import Submission.Proof66.Work66.MeanField

/-! Linearized transfer errors and the sparse-tag upper estimate. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Erdos66.SlotGuard
open scoped Classical
namespace E66.Radix.WordQuery

private lemma bonf {α : Type*} (s : Finset α) (g : α → ℝ) (hg : ∀ i∈s, g i ∈ Set.Icc 0 1) :
    1 - ∑ i∈s, g i ≤ ∏ i∈s, (1-g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : 0 ≤ 1-g a := sub_nonneg.mpr (hg _ (mem_insert_self ..)).2
    have he := mul_le_mul_of_nonneg_left (ih (fun i hi => hg i (mem_insert_of_mem hi))) h
    have hf := mul_nonneg (hg a (mem_insert_self ..)).1 (sum_nonneg (fun i hi => (hg i (mem_insert_of_mem hi)).1))
    rw [sum_insert ha, prod_insert ha]; linarith

def guardLoss (q : WordQuery) (L : Layout) : ℝ := ∑ k : Fin q.depth, 1 / ((q.slotAt L k).S : ℝ)

lemma guardLoss_nonneg (q : WordQuery) (L : Layout) : 0≤q.guardLoss L := sum_nonneg (fun _ _ => by positivity)

lemma guard_bounds (q : WordQuery) (L : Layout) (z : ℝ) (hz : q.guardLoss L ≤ z) (hz' : z ≤ 1/2) :
    1-z ≤ q.guardLow L ∧ q.guardHigh L ≤ 1+2*z := by
  have hz0 := (q.guardLoss_nonneg L).trans hz
  have hp (k : Fin q.depth) : (1/((q.slotAt L k).S:ℝ)) ∈ Set.Icc 0 1 := by
    have h : 1 < ((q.slotAt L k).S:ℝ) := by exact_mod_cast (q.slotAt L k).hS
    exact ⟨by positivity, (div_le_one (by positivity)).mpr h.le⟩
  have hL : 1-z ≤ q.guardLow L := (sub_le_sub_left hz 1).trans (bonf _ _ (fun i _ => hp i))
  have hG : q.guardLow L * q.guardHigh L ≤ 1 := calc
    _ = ∏ k : Fin q.depth, ((1-1/((q.slotAt L k).S:ℝ)) * (1+1/((q.slotAt L k).S:ℝ))) := by rw [guardLow, guardHigh, prod_mul_distrib]
    _ ≤ ∏ _k : Fin q.depth, (1:ℝ) := by
      apply prod_le_prod
      · exact fun k _ => mul_nonneg (sub_nonneg.mpr (hp k).2) (by positivity)
      · exact fun k _ => by nlinarith [sq_nonneg (1/((q.slotAt L k).S:ℝ))]
    _ = 1 := by simp
  have hg0 : 0 ≤ q.guardHigh L := prod_nonneg (fun k _ => by positivity)
  have hz1 : (1-z)*(q.guardHigh L) ≤ 1 := (mul_le_mul_of_nonneg_right hL hg0).trans hG
  have hz2 : 1 ≤ (1-z)*(1+2*z) := by nlinarith [mul_nonneg hz0 (show 0≤1-2*z by linarith)]
  exact ⟨hL, (mul_le_mul_iff_right₀ (show 0<1-z by linarith)).mp (hz1.trans hz2)⟩

lemma value_error (q : WordQuery) (L : Layout) (hJ : 0 < q.J) {δ : ℝ} (hδ : δ ≤ 1/4)
    (ha : 2*(q.J:ℝ)/L.M q.base ≤ δ) (hg : q.guardLoss L ≤ δ)
    (hflat : ∀ ex ey : Fin q.depth → Bit, |(∑ j : q.keep, ∏ k ∈ q.shared, (q.countCell L k.val j.val (ex k) (ey k):ℝ)) - q.J| ≤ δ*q.J) :
    |q.value L-1| ≤ 16*δ := by
  have hd := (q.guardLoss_nonneg L).trans hg
  have h := q.value_all_bounds L hJ (by linarith : δ ≤ 1) hflat
  have g := q.guard_bounds L δ hg (by linarith)
  have p : 0≤1-δ := by linarith
  have ga : 0≤q.guardLow L := p.trans g.1
  have gb : 0≤q.guardHigh L := prod_nonneg fun k _ => by positivity
  have hlo : (1-δ)^4 ≤ q.value L := calc
    _ = ((1-δ) * (1-δ)^2 * (1-δ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul (sub_le_sub_left ha 1) (pow_le_pow_left₀ p g.1 _) (sq_nonneg _) (p.trans (sub_le_sub_left ha 1))) p).trans h.1
  have hup : q.value L ≤ (1+δ)^2*(1+2*δ)^2 := h.2.trans <| calc
    (1+2*(q.J:ℝ)/L.M q.base) * q.guardHigh L ^ 2 * (1+δ) ≤ (1+δ)*(1+2*δ)^2*(1+δ) := by
      gcongr <;> exact g.2
    _ = _ := by ring
  have h1 : 1-4*δ ≤ (1-δ)^4 := by nlinarith [sq_nonneg ((1-δ)^2 - 1),sq_nonneg δ]
  have h2 : (1+δ)^2*(1+2*δ)^2 ≤ 1+16*δ := by
    calc
      _ = 1 + δ * (6 + 13*δ + 12*δ^2 + 4*δ^3) := by ring
      _ ≤ 1 + δ * (6 + 13*(1/4) + 12*(1/4)^2 + 4*(1/4)^3) := by gcongr
      _ ≤ _ := by nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma value_bad (q : WordQuery) (L : Layout) (hJ : 0 < q.J)
    (ha : 2*(q.J:ℝ)/L.M q.base ≤ 1) (hg : q.guardLoss L ≤ 1/2)
    (h2 : ∀ j : q.keep, ∀ k ∈ q.shared, ∀ ex ey, q.countCell L k j ex ey ≤ 2) :
    q.value L ≤ 8*((q.keep.card:ℝ)*2^q.shared.card/q.J) := by
  have h := q.value_bad_upper L hJ h2
  have he := q.guard_bounds L (1/2) hg le_rfl
  have hb : q.guardHigh L ≤ 2 := by linarith
  have hb0 : 0 ≤ q.guardHigh L := prod_nonneg fun k _ => by positivity
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (1+1:ℝ)*2^2 := by gcongr
    _ = _ := by norm_num

end E66.Radix.WordQuery
