import Submission.TagLock

/-! Reading ultrametric pair distances by a single globally chosen pivot. -/

open Finset
namespace Erdos104.DistancePivot
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
variable {ι A B Γ K : Type*}

lemma order_pairs [LinearOrder Γ] (S : Finset ι) (d : ι → Γ) :
    S.card^2 ≤ 2 * ∑ i ∈ S, (S.filter fun j => d i ≤ d j).card := by
  let u (i j : ι) : ℕ := if d i ≤ d j then 1 else 0
  have hu i j : 1 ≤ u i j + u j i := by
    rcases le_total (d i) (d j) with h|h <;> simp [u,h]
  have h := sum_le_sum (s:=S) (fun i _ => sum_le_sum (s:=S) (fun j _ => hu i j))
  have hr : (∑ i ∈ S, ∑ j ∈ S, u j i) = ∑ i ∈ S, ∑ j ∈ S, u i j := sum_comm
  simp only [sum_add_distrib,hr, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  simpa only [pow_two,card_filter, u,two_mul] using h

lemma sum_pullback [Fintype B] (S : Finset ι) (b : ι → B) (w : B → ℕ) {k : ℕ}
    (hk : ∀ j, (S.filter (fun e => b e = j)).card ≤ k) : ∑ e ∈ S, w (b e) ≤ k * ∑ j, w j := by
  rw [← sum_fiberwise S b (fun e => w (b e)), mul_sum]
  apply sum_le_sum; intro j _
  calc ∑ e ∈ S.filter (fun e => b e = j), w (b e) = ∑ _e ∈ S.filter (fun e => b e = j), w j :=
        sum_congr rfl fun e he => congrArg w (mem_filter.mp he).2
       _ ≤ _ := by simpa using Nat.mul_le_mul_right (w j) (hk j)

def loss (k l : ℕ) := l*(2*k*l)

/-- For an arbitrary row-wise ordered cost, one reference column is no larger
than the cost of a positive proportion of the *actual* marks. -/
theorem lower_pivot [Fintype A] [Fintype B] [Nonempty B] [LinearOrder Γ]
    (E : Finset ι) (a : ι → A) (b : ι → B) (d : A → B → Γ) {n k l : ℕ}
    (hk : TriangleGauge.cap E (fun e => (a e,b e)) k) (hAB : Fintype.card A * Fintype.card B ≤ n)
    (hd : n ≤ l*E.card) : ∃ j : B, n ≤ loss k l * (E.filter fun e => d (a e) j ≤ d (a e) (b e)).card := by
  let F (i : A) := E.filter fun e => a e = i
  let C (i : A) (j : B) := ((F i).filter fun e => d i j ≤ d i (b e)).card
  let G (j : B) := E.filter fun e => d (a e) j ≤ d (a e) (b e)
  have H1 (i : A) (j : B) : ((F i).filter fun e => b e=j).card ≤ k := by
    apply le_trans _ (hk (i,j))
    apply card_le_card
    intro e he
    obtain ⟨hi,hj⟩ := mem_filter.mp he
    obtain ⟨hE,hai⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hE,Prod.ext hai hj⟩
  have H2 (i : A) : (F i).card ^ 2 ≤ (2*k)*∑ j, C i j := by
    have h := order_pairs (F i) (fun e => d i (b e))
    rw [mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (sum_pullback (F i) b (C i) (H1 i)))
  have H3 (j : B) : (∑ i, C i j) = (G j).card := by
    rw [card_eq_sum_card_fiberwise (s:=G j) (t:=univ) (f:=a) (by simp)]
    apply sum_congr rfl; intro i _; apply congrArg card; ext e
    simp only [F,G,mem_filter]; grind
  obtain ⟨j,_,hmax⟩ := (univ : Finset B).exists_max_image (fun j => (G j).card) univ_nonempty
  refine ⟨j,?_⟩
  have hF : (∑ i, (F i).card) = E.card := (card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=a) (by simp)).symm
  have hsq := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => (F i).card)
  rw [hF,card_univ,Nat.cast_id] at hsq
  have hsum := sum_le_sum (s:=univ) fun i _ => H2 i
  rw [← mul_sum, sum_comm] at hsum
  simp only [H3] at hsum
  have hg : (∑ j', (G j').card) ≤ Fintype.card B*(G j).card := (sum_le_sum hmax).trans_eq (by simp)
  have h' := hsq.trans (Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hg)))
  have h'' : E.card^2 ≤ (2*k)*n*(G j).card := h'.trans (by
    calc _ = (2*k)*(Fintype.card A*Fintype.card B)*(G j).card := by ring
         _ ≤ _ := by gcongr)
  have h''' := h''.trans (Nat.mul_le_mul_right (G j).card (Nat.mul_le_mul_left (2*k) hd))
  have he : E.card ≤ (2*k*l)*(G j).card := by
    by_cases hE : E.card = 0
    · simp [hE]
    · apply Nat.le_of_mul_le_mul_left (c:=E.card) _ (Nat.pos_of_ne_zero hE)
      simpa only [pow_two, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h'''
  exact hd.trans (by simpa only [loss,Nat.mul_assoc] using Nat.mul_le_mul_left l he)

section Valued
variable [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

def unit (t : Γ) : Additive Γˣ := Additive.ofMul (if h : t=0 then 1 else Units.mk0 t h)

lemma coe_unit {t : Γ} (ht : t ≠ 0) : ((unit t).toMul : Γ) = t := by simp [unit,ht]

lemma unit_inj {s t : Γ} (hs : s ≠ 0) (ht : t ≠ 0) (h : unit s = unit t) : s = t := by
  simpa only [coe_unit hs,coe_unit ht] using congrArg (fun a : Additive Γˣ => (a.toMul : Γ)) h

lemma unit_mul {s t : Γ} (hs : s ≠ 0) (ht : t ≠ 0) : unit (s*t) = unit s + unit t := by
  apply Units.ext (show (((unit (s*t)).toMul : Γˣ) : Γ) = (unit s).toMul * ((unit t).toMul : Γ) from ?_)
  rw [coe_unit (mul_ne_zero hs ht),coe_unit hs,coe_unit ht]

/-- Select a globally fixed reference in the closed ball of sufficiently many
actual pairs. A *single endpoint* then determines the exact pair distance. -/
theorem difference [Fintype A] [Fintype B] [Nonempty B] (E : Finset ι) (a : ι → A) (b : ι → B)
    (x : A → K) (y : B → K) {n k l : ℕ} (hk : TriangleGauge.cap E (fun e => (a e,b e)) k)
    (hAB : Fintype.card A * Fintype.card B ≤ n) (hd : n ≤ l*E.card) :
    ∃ F ⊆ E, ∃ f : A → Additive Γˣ, ∃ g : B → Additive Γˣ,
      n ≤ (2*loss k l)*F.card ∧ ∀ e ∈ F, unit (v (x (a e)-y (b e))) = f (a e)+g (b e) := by
  obtain ⟨j,hj⟩ := lower_pivot E a b (fun i j => v (x i-y j)) hk hAB hd
  let S := E.filter fun e => v (x (a e)-y j) ≤ v (x (a e)-y (b e))
  let L (e : ι) (b' : Bool) : Prop := if b' then v (x (a e)-y (b e)) = v (x (a e)-y j)
    else v (x (a e)-y (b e)) = v (y (b e)-y j)
  obtain ⟨b',F,hFS,hs,hL⟩ := TriangleGauge.choose_color S L (by
    intro e he
    rcases eq_or_lt_of_le (mem_filter.mp he).2 with hh|hh
    · exact ⟨true,hh.symm⟩
    · refine ⟨false,?_⟩
      have h := v.map_sub_eq_of_lt_left hh
      rw [show (x (a e)-y (b e))-(x (a e)-y j) = -(y (b e)-y j) by ring, v.map_neg] at h
      exact h.symm)
  have hsize : n ≤ (2*loss k l)*F.card := by
    have h := hj.trans (Nat.mul_le_mul_left _ hs)
    simpa only [Fintype.card_bool,Nat.mul_left_comm,Nat.mul_assoc] using h
  refine ⟨F,hFS.trans (filter_subset _ _),?_,?_,hsize,?_⟩
  · exact fun i => if b' then unit (v (x i-y j)) else 0
  · exact fun i => if b' then 0 else unit (v (y i-y j))
  · intro e he
    cases b' <;> simpa using congrArg unit (hL e he)
end Valued
end
end Erdos104.DistancePivot
