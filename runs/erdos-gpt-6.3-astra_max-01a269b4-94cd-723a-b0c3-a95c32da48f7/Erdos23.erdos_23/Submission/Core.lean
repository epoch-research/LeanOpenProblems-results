import Submission.Pentagon

/-! # Extending a dense pentagon core to the full graph -/

open SimpleGraph Finset
namespace Erdos23.Pentagon
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Every independent set of the pentagon fits in an open neighborhood. -/
lemma cover (P : I → Prop) (h : ∀ i j, link i j → P i → ¬P j) :
    ∃ i, ∀ j, P j → link i j := by
  classical
  have he : ∀ f : I → Bool, (∀ i, ¬(f i = true ∧ f (i+1) = true)) →
      ∃ i, ∀ j, f j = true → link i j := by unfold link; decide +kernel
  obtain ⟨i,hi⟩ := he (fun i => decide (P i)) (by
    simp only [decide_eq_true_eq]; exact fun i h' => h i _ (Or.inl rfl) h'.1 h'.2)
  exact ⟨i, fun j hj => hi j (decide_eq_true hj)⟩

def gap (A : I → V → Prop) (x : V) := ¬∃ i, A i x

lemma dominates (x : V) (A : I → V → Prop) :
    d G x ≤ sz (gap A) + ∑ i, near G x (A i) := by
  unfold d sz near
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : gap A y
  · rw [yes hy]
    exact (a_le G _ _).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => mul_nonneg (a_nonneg _ _ _) (zero_ind _)))
  · rw [no hy,zero_add]
    unfold gap at hy
    obtain ⟨j,hj⟩ := not_not.mp hy
    have ht := single_le_sum (s := (univ : Finset I))
      (f := fun i => a G x y * ind (A i y))
      (fun _ _ => mul_nonneg (a_nonneg _ _ _) (zero_ind _)) (mem_univ j)
    rwa [yes hj,mul_one] at ht

lemma near_pos {x : V} {P : V → Prop} (h : 0 < near G x P) :
    ∃ y, P y ∧ G.Adj x y := by
  by_contra! he
  have hz : near G x P = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : P y
    · simp [a,he y hy]
    · simp [hy]
  exact h.ne hz.symm

/-- The missing-neighbor bound is for each individual vertex, not just on average. -/
structure Core (r : ℝ) (A : I → V → Prop) : Prop where
  disj : ∀ x i j, A i x → A j x → i = j
  adj : ∀ x y i j, A i x → A j y → G.Adj x y → link i j
  rest : sz (gap A) ≤ r/1000
  upper : ∀ i, sz (A i) ≤ 101*r/100
  lower : ∀ i, 199*r/100 ≤ sz (A (i+1)) + sz (A (i+4))
  rich : ∀ x i j, A i x → link i j → sz (A j) - r/1000 ≤ near G x (A j)

section
variable {G} {r : ℝ} {A : I → V → Prop} (H : Core G r A)
include H

/-- Assign all vertices, keeping the assignment of the core, so large
neighborhoods in the core always have a correct label. -/
lemma Core.assign (h : G.CliqueFree 3) (hr : 0 ≤ r) (x : V) :
    ∃ i, (∀ j, A j x → i = j) ∧ (∀ j, r/1000 < near G x (A j) → link i j) := by
  have pos (j : I) (hj : r/1000 < near G x (A j)) : ∃ y, A j y ∧ G.Adj x y :=
    near_pos G (lt_of_le_of_lt (by positivity) hj)
  by_cases hx : ∃ i, A i x
  · obtain ⟨i,hi⟩ := hx
    refine ⟨i,fun j hj => H.disj x i j hi hj,fun j hj => ?_⟩
    obtain ⟨y,hy,hxy⟩ := pos j hj
    exact H.adj x y i j hi hy hxy
  · obtain ⟨i,hi⟩ := cover (fun j => r/1000 < near G x (A j)) (by
      intro j k hjk hj hk
      obtain ⟨y,hy,hxy⟩ := pos j hj
      linarith only [hk,H.rich y j k hy hjk,near_pair G h hxy (A k)])
    exact ⟨i,fun j hj => (hx ⟨j,hj⟩).elim,hi⟩

variable (f : V → I) (ha : ∀ x j, A j x → f x = j)
  (hb : ∀ x j, r/1000 < near G x (A j) → link (f x) j)

include hb in
lemma Core.strong (hr : 0 ≤ r) (x : V) (hx : 8*r/5 < d G x) (k : I) (hk : link (f x) k) :
    11*r/20 < near G x (A k) := by
  have h1 (j : I) (hj : ¬link (f x) j) : near G x (A j) ≤ r/1000 :=
    le_of_not_gt fun h' => hj (hb x j h')
  let i := f x
  have it : ∀ i : I, ¬link i i ∧ ¬link i (i+2) ∧ ¬link i (i+3) := by unfold link; decide
  obtain ⟨n0,n2,n3⟩ := it (f x)
  have sh : (∑ j, near G x (A (i+j))) = ∑ j, near G x (A j) :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  rw [Fin.sum_univ_five,add_zero] at sh
  have ht : near G x (A (i+1)) + near G x (A (i+4)) > 157*r/100 := by
    unfold i at sh ⊢
    linarith only [hx,H.rest,hr,dominates G x A,sh,h1 _ n0,h1 _ n2,h1 _ n3]
  have hl (j : I) := (near_le G x (A j)).trans (H.upper j)
  rcases (alt _ _).mp hk with rfl|rfl <;> change _ < near G x (A (i+_)) <;>
    linarith only [ht,hl (i+1),hl (i+4),hr]

include ha hb in
lemma Core.errors (hr : 0 ≤ r) (x : V) :
    near G x (fun y => ¬link (f x) (f y)) ≤ 6*r/1000 := by
  let B (i : I) (y : V) := A i y ∧ ¬link (f x) i
  have hb' (i : I) : near G x (B i) ≤ r/1000 := by
    by_cases hi : link (f x) i
    · have h0 : near G x (B i) = 0 := by simp [near,B,hi]
      rw [h0]; positivity
    · have h0 : B i = A i := by funext y; simp [B,hi]
      rw [h0]; exact le_of_not_gt fun hh => hi (hb x i hh)
  have est : near G x (fun y => ¬link (f x) (f y)) ≤ sz (gap A) + ∑ i, near G x (B i) := by
    unfold near sz
    rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hi (i : I) (_ : i ∈ univ) := mul_nonneg (a_nonneg G x y) (zero_ind (B i y))
    by_cases hw : ¬link (f x) (f y)
    · rw [yes hw,mul_one]
      by_cases hy : ∃ i, A i y
      · obtain ⟨j,hj⟩ := hy
        have he := single_le_sum hi (mem_univ j)
        have he' : B j y := ⟨hj,ha y j hj ▸ hw⟩
        rw [yes he',mul_one] at he
        exact he.trans (le_add_of_nonneg_left (zero_ind _))
      · rw [yes (show gap A y from hy)]
        exact (a_le G _ _).trans (le_add_of_nonneg_right (sum_nonneg hi))
    · rw [no hw,mul_zero]; exact add_nonneg (zero_ind _) (sum_nonneg hi)
  have hs := sum_le_sum (s:=univ) fun i _ => hb' i
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have hc : Fintype.card I = 5 := Fintype.card_fin _
  rw [hc] at hs
  push_cast at hs
  linarith only [est,H.rest,hs]

include ha in
lemma Core.deficit (x : V) (hw : d G x ≤ 8*r/5) :
    39*r/100 ≤ ∑ y, (1-a G x y)*ind (link (f x) (f y)) := by
  let i := f x
  have hl : sz (A (i+1)) + sz (A (i+4)) ≤ ∑ y, ind (link (f x) (f y)) := by
    unfold sz
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : A (i+1) y
    · have ht : ¬A (i+4) y := by
        have hh : ∀ j : I, j+1 ≠ j+4 := by decide
        exact fun h' => hh i (H.disj y _ _ hy h')
      have hh : link (f x) (f y) := (alt _ _).mpr (.inl (ha y _ hy))
      rw [yes hy,no ht,yes hh,add_zero]
    · rw [no hy,zero_add]
      by_cases ht : A (i+4) y
      · have hh : link (f x) (f y) := (alt _ _).mpr (.inr (ha y _ ht))
        rw [yes ht,yes hh]
      · rw [no ht]; exact zero_ind _
  simp only [sub_mul,one_mul,sum_sub_distrib]
  have hd : ∑ y, a G x y * ind (link (f x) (f y)) ≤ d G x :=
    sum_le_sum fun y _ => mul_le_of_le_one_right (a_nonneg G x y) (ind_one _)
  linarith only [hl,hd,H.lower i,hw]

end

theorem of_core (n : ℕ) (hv : Fintype.card V = 5*n) (h : G.CliqueFree 3)
    {A : I → V → Prop} (H : Core G n A) : CanDelete G (n^2) := by
  classical
  let r : ℝ := n
  have hr : 0 ≤ r := Nat.cast_nonneg n
  choose f ha hb using H.assign h hr
  let u (x y : V) := if d G x ≤ 8*r/5 then
      a G x y * ind (¬link (f x) (f y)) else 0
  have hu (x y : V) : 0 ≤ u x y := by
    unfold u; split
    · exact mul_nonneg (a_nonneg _ _ _) (zero_ind _)
    · exact le_rfl
  apply of_label G f u n hv hu
  · intro x y hw
    by_cases hx : d G x ≤ 8*r/5
    · exact le_add_of_le_of_nonneg (by simp [u,hx,hw]) (hu y x)
    by_cases hy : d G y ≤ 8*r/5
    · have hw' : ¬link (f y) (f x) := fun hh => hw (symm hh)
      exact le_add_of_nonneg_of_le (hu x y) (by simp [u,hy,hw',a_symm G y x])
    have hn : ¬G.Adj x y := by
      intro hxy
      obtain ⟨k,hk,hk'⟩ := coincide _ _ hw
      have h1 := H.strong f hb hr x (lt_of_not_ge hx) k hk
      have h2 := H.strong f hb hr y (lt_of_not_ge hy) k hk'
      unfold r at hr
      linarith only [h1,h2,hr,H.upper k,near_pair G h hxy (A k)]
    rw [show a G x y = 0 by simp [a,hn]]
    exact add_nonneg (hu _ _) (hu _ _)
  · rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : d G x ≤ 8*r/5
    · simp only [u,if_pos hx]
      have hi := H.errors f ha hb hr x
      unfold near at hi
      unfold r at hr
      linarith only [hi,hr,H.deficit f ha x hx]
    · simp only [u,if_neg hx,sum_const_zero,mul_zero]
      exact sum_nonneg fun y _ => mul_nonneg (sub_nonneg.mpr (a_le G x y)) (zero_ind _)

end
end Erdos23.Pentagon
