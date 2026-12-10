import Submission.RemoteGeomRows

/-! The overlap, gap and two full guarded keys on possibly far apart stages. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout
variable {A : Layout} {s t n : ℕ} {X : Finset Pair} {U V B : ℕ → ℕ}

abbrev oldOnly (A : Layout) (s t : ℕ) (U : ℕ → ℕ) := span (oneCost A U) (A.lo s) (min (A.hi s) (A.lo t))
abbrev ov (A : Layout) (s t : ℕ) (w : ℕ → ℕ) := span w (A.lo t) (A.hi s)
abbrev gap (A : Layout) (s t : ℕ) := span A.M (A.hi s) (A.lo t)
abbrev lowerCost (A : Layout) (s t : ℕ) (U V : ℕ → ℕ) :=
  P A.M (A.lo s) * oldOnly A s t U * ov A s t (twoCost A V) * gap A s t

lemma through_old (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n)
    (C : ℕ) (hc : (X.image (modL A (A.lo s))).card ≤ C) (w : ℕ → ℕ)
    (hw : ∀ f, A.Common s t f → Branch A X f (w f)) :
    (X.image (modL A (A.hi s))).card ≤ C * oldOnly A s t U * ov A s t w := by
  have head := prefix_bound (le_min h.ws h.lo) (oneCost A U) hc
    (fun f hl hr => branch_old hb he ⟨hl,lt_of_lt_of_le hr (min_le_left ..)⟩)
  rcases le_total (A.lo t) (A.hi s) with ho|ho
  · rw [min_eq_right ho] at head
    exact prefix_bound ho w head (fun f hl hr => hw f ⟨⟨h.lo.trans hl,hr⟩,hl,hr.trans_le h.hi⟩) |>.trans_eq
      (by simp only [oldOnly,min_eq_right ho,ov])
  · simpa only [oldOnly,min_eq_left ho,ov,span,Ico_eq_empty_of_le ho,prod_empty,mul_one] using head

lemma lower_prefix (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n) :
    (X.image (modL A (Zidx A s t))).card ≤ lowerCost A s t U V := by
  have H := through_old h hb he _ (univ_bottom _ _ _) _ (fun _ hf => branch_two hb he hf)
  rcases le_total (A.lo t) (A.hi s) with ho|ho
  · simpa only [lowerCost,Zidx,max_eq_left ho,gap,span,Ico_eq_empty_of_le ho,prod_empty,mul_one] using H
  · rw [Zidx,max_eq_right ho]; exact prefix_bound ho A.M H (fun _ _ _ => branch_free)

lemma above_big_bottom (h : Windows A s t) (he : X ⊆ A.edges s t n) (v : Key)
    (hv : ∀ z ∈ X, A.keyAt t z.2=v) (w : ℕ → ℕ) (hw : ∀ f, A.Common s t f → Branch A X f (w f)) :
    (X.image (modL A (Zidx A s t))).card ≤ ov A s t w := by
  have H := right_bottom h.wt (edges_sums he) v hv
  rcases le_total (A.lo t) (A.hi s) with ho|ho
  · rw [Zidx,max_eq_left ho]; simpa only [one_mul] using prefix_bound ho w H
      (fun f hl hr => hw f ⟨⟨h.lo.trans hl,hr⟩,hl,hr.trans_le h.hi⟩)
  · simpa only [Zidx,max_eq_right ho,ov,span,Ico_eq_empty_of_le ho,prod_empty] using H

theorem old_key (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n)
    (v : Key) (hv : ∀ z ∈ X, A.keyAt s z.1=v) : X.card ≤ oldOnly A s t U * ov A s t (twoCost A B) := by
  have H := through_old h hb he _ (left_bottom h v hv) _ (fun _ hf => branch_code hb he hf v hv)
  simpa only [one_mul,mul_one] using (finish (edges_sums he) A (A.hi s)).trans
    (Nat.mul_le_mul H (left_top h.ws le_rfl v hv))

lemma two_keys_of_branches (h : Windows A s t) (he : X ⊆ A.edges s t n) (v u : Key)
    (hv : ∀ z ∈ X, A.keyAt s z.1=v) (hu : ∀ z ∈ X, A.keyAt t z.2=u)
    (w : ℕ → ℕ) (hw : ∀ f, A.Common s t f → Branch A X f (w f)) : X.card ≤ ov A s t w := by
  simpa only [mul_one] using (finish (edges_sums he) A (Zidx A s t)).trans
    (Nat.mul_le_mul (above_big_bottom h he u hu w hw) (left_top h.ws (le_max_left ..) v hv))

theorem two_keys (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (v u : Key)
    (hv : ∀ z ∈ X, A.keyAt s z.1=v) (hu : ∀ z ∈ X, A.keyAt t z.2=u) : X.card ≤ ov A s t (twoCost A B) :=
  two_keys_of_branches h he v u hv hu _ (fun _ hf => branch_code hb he hf v hv)

/-- Only common labels need be readable. In particular nothing in the star/raw
bounds assumes far-apart stages share the same lower tag reservoir. -/
theorem two_keys_read (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n)
    (hd : P A.K (A.hi s) ∣ P A.M (A.lo t)) (v u : Key)
    (hv : ∀ z ∈ X, A.keyAt s z.1=v) (hu : ∀ z ∈ X, A.keyAt t z.2=u) : X.card ≤ ov A s t B :=
  two_keys_of_branches h he v u hv hu B (fun _ hf => branch_code_read hb he hf
    (dvd_trans (P_dvd hf.1.2) (dvd_trans hd (P_dvd hf.2.1))) v hv)

/-- One tiny partner even across *all* small stages and bins, without a mask assumption. -/
theorem tiny_key (ht : A.lo t ≤ A.hi t) (hn : Sums X n) (v : Key) (hv : ∀ z ∈ X, A.keyAt t z.2=v)
    (ha : ∀ z ∈ X, z.1 < P A.M (A.lo t)) : X.card ≤ 1 := by
  apply card_le_one.mpr; intro z hz w hw; apply fst_inj hn hz hw
  have H := card_le_one.mp (right_bottom ht hn v hv) _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)
  simpa only [modL,Nat.mod_eq_of_lt (ha z hz),Nat.mod_eq_of_lt (ha w hw)] using H

end Erdos66.Geom.Remote
