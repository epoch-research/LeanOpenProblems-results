import Submission.Proof.Work.PolarPeelMark32

/-! # Parent caps and actual queries after a canonical peel

A grade batch is a finset of *actual subspaces*. Charge precisely those old selected
pairs with a corresponding universal query, not all points of an exempt rectangle.
-/
noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5

section Misc
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Monotonicity in the nominal upper radius. -/
theorem good_enlarge {Cn : ℕ → Space V → Prop} {p e R S : ℕ} {X : Finset (Space V)}
    (h : Good Cn p e R X) (hRS : R ≤ S) : Good Cn p e S X where
  mem_carrier := h.mem_carrier
  size := h.size.trans (Nat.pow_le_pow_left hRS _)
  cap j hej hj J hJ := (h.cap j hej hj J hJ).trans (Nat.pow_le_pow_left hRS _)

/-- A fixed common scale multiplier works for every batch and positive order gap. -/
abbrev expansion (p M : ℕ) := (M+1)^p

theorem expansion_pos (p M : ℕ) : 0 < expansion p M := pow_pos (Nat.succ_pos M) p

theorem expansion_le_scale (p M R : ℕ) : R ≤ expansion p M * R := by
  calc R = 1 * R := (one_mul _).symm
       _ ≤ _ := Nat.mul_le_mul_right R (expansion_pos p M)

private theorem expand_cap {k p v M R n : ℕ} (hk : k ≤ p) (hv : 0 < v)
    (h : n ≤ M^k * R^v) : n ≤ (expansion p M * R)^v := by
  rw [mul_pow]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.pow_le_pow_left (Nat.le_succ M) k).trans <|
    (Nat.pow_le_pow_right (Nat.succ_pos M) hk).trans <| Nat.le_self_pow hv.ne' _

end Misc

section Batch
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : Type*}
  {Cn : ℕ → Space V → Prop} {p e r R M k : ℕ} {Xc X : Finset (Space V)}

variable (C : PeelCert Cn p e r Xc)

/-- The fixed-grade family as a plain finset of subspaces, as used by f311. -/
def batch (k : ℕ) : Finset (Space V) := by classical exact (C.atGrade k).image Mark.space

@[simp] theorem mem_batch {J : Space V} : J ∈ batch C k ↔
    ∃ t ∈ C.atGrade k, t.space = J := by classical simp [batch]

theorem Mark.order_of_grade {t : Mark Cn p e} (h : t.grade = k) : t.order = e+k := by
  have := t.lo; unfold Mark.grade at h; omega

theorem mem_canon_batch {J : Space V} (hJ : J ∈ batch C k) : Cn (e+k) J := by
  obtain ⟨t,ht,rfl⟩ := (mem_batch C).mp hJ
  rw [← Mark.order_of_grade (C.mem_atGrade.mp ht).2]
  exact t.canon

/-- Old sites are kept as an ordinary finset throughout; membership in the actual
residual implies the original homogeneity. -/
theorem residual_good (hm : ∀ J ∈ Xc, Cn e J) (hsize : Xc.card ≤ r^(p-e)) :
    Good Cn p e r C.rest := by
  classical
  refine ⟨fun J hJ => hm J (C.rest_subset hJ), (card_le_card C.rest_subset).trans hsize, ?_⟩
  intro j hej hj J hJ
  let t : Mark Cn p e := ⟨j,J,hej,hj,hJ⟩
  apply le_trans _ (C.good t)
  apply card_le_card
  intro U hU
  obtain ⟨hx,hx'⟩ := mem_inside.mp hU
  exact OwnPeel.mem_trace.mpr ⟨hx, hm _ (C.rest_subset hx), hx'⟩

/-- The zero-grade bound for proper-cut charging; no overfull zero-grade tests. -/
theorem zero_cap (h : Unique Cn) (t : Mark Cn p e) (hz : t.grade = 0) :
    (OwnPeel.trace Mark.test Xc t).card ≤ 1 := by
  have ht : Cn e t.space := by simpa only [Mark.order_of_grade hz,Nat.add_zero] using t.canon
  refine card_le_one.mpr fun A hA B hB => ?_
  obtain ⟨_,ha,hle⟩ := OwnPeel.mem_trace.mp hA
  obtain ⟨_,hb,hle'⟩ := OwnPeel.mem_trace.mp hB
  exact (h ha ht hle).trans (h hb ht hle').symm

theorem grade_pos_of_mem (h : Unique Cn) {t : Mark Cn p e} (ht : t ∈ C.names) : 0 < t.grade := by
  by_contra! hn
  have h0 := Nat.eq_zero_of_le_zero hn
  have h₁ := C.rich t ht
  have h₂ := zero_cap (Xc := C.before t) h t h0
  exact h₁.not_ge (by simpa only [h0, pow_zero] using h₂)

/-- Loss `D` may come from a parent-small maximal null as well as a true `cap`.
Only additivity over the disjoint currently returned supports is used. -/
theorem count_batch (hscale : R ≤ M*r) (hXc : Xc ⊆ X) {j D : ℕ} (hk : k ≤ j)
    {J : Space V} (hcap : (inside X J).card ≤ D*R^j) :
    (inside (batch C k) J).card ≤ D*M^k * R^(j-k) := by
  classical
  let H := (C.atGrade k).filter fun t => t.space ≤ J
  have h : H.card * (r^k+1) ≤ (inside X J).card :=
    C.filter_card_mul_le (lower := r^k+1) (Q := fun t => t.space ≤ J) (fun t ht => by
      obtain ⟨hn,hg⟩ := C.mem_atGrade.mp ht
      simpa only [OwnPeel.Cert.support,hg] using Nat.succ_le_of_lt (C.rich t hn))
      (fun t ht h x hx => mem_inside.mpr ⟨hXc (C.inside (C.mem_atGrade.mp ht).1 hx),
        (OwnPeel.mem_trace.mp hx).2.2.trans h⟩)
  have h' : (inside (batch C k) J).card ≤ H.card := by
    unfold inside batch
    rw [filter_image]
    exact card_image_le
  apply Nat.le_of_mul_le_mul_right (c := r^k+1) _ (Nat.succ_pos _)
  calc
    _ ≤ H.card * (r^k+1) := Nat.mul_le_mul_right _ h'
    _ ≤ D * R^j := h.trans hcap
    _ = (D * R^(j-k)) * R^k := by rw [mul_assoc,pow_sub_mul_pow R hk]
    _ ≤ (D * R^(j-k)) * (M*r)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale k)
    _ = (D * M^k * R^(j-k)) * r^k := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

@[simp] theorem inside_top (S : Finset (Space V)) : inside S ⊤ = S := by ext; simp

theorem batch_good (huniq : Unique Cn) (hscale : R ≤ M*r) (hXc : Xc ⊆ X)
    (gX : Good Cn p e R X) (hk : e+k < p) :
    Good Cn p (e+k) (expansion p M * R) (batch C k) := by
  classical
  refine ⟨fun _ h => mem_canon_batch C h, ?_, ?_⟩
  · apply expand_cap (k := k) (M := M) (R := R) (by omega) (by omega)
    have h := count_batch C (k := k) hscale hXc (J := ⊤) (j := p-e) (D := 1) (by omega)
      (by simpa using gX.size)
    simpa only [inside_top,one_mul,show p-e-k = p-(e+k) by omega] using h
  · intro j hqj hj J hJ
    obtain rfl | hp := eq_or_lt_of_le hqj
    · rw [Nat.sub_self,pow_zero]
      refine card_le_one.mpr fun A hA B hB => ?_
      obtain ⟨ha,hal⟩ := mem_inside.mp hA
      obtain ⟨hb,hbl⟩ := mem_inside.mp hB
      exact (huniq (mem_canon_batch C ha) hJ hal).trans (huniq (mem_canon_batch C hb) hJ hbl).symm
    · apply expand_cap (k := k) (by omega) (by omega)
      have h := count_batch C (k := k) hscale hXc (J := J) (j := j-e) (D := 1) (by omega)
        (by simpa only [one_mul] using gX.cap j (by omega) hj J hJ)
      simpa only [one_mul,show j-e-k = j-(e+k) by omega] using h

/-- Parent-small implies promoted-small on *every* actual maximal space, even
when the promoted budget has only one remaining power. -/
theorem rich_up (hscale : R ≤ M*r) (hXc : Xc ⊆ X) (hk : e+k < p)
    {J : Space V} {L : ℕ}
    (hr : Rich (batch C k) (p-(e+k)) (expansion p M * R) (L*expansion p M) J) :
    Rich X (p-e) R L J := by
  contrapose! hr
  unfold Rich at *
  push Not at *
  have h := count_batch C hscale hXc (j := p-e-1) (by omega : k ≤ p-e-1) hr
  refine h.trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ M) k).trans
      (Nat.pow_le_pow_right (Nat.succ_pos M) (by omega : k ≤ p))
  · rw [show p-e-1-k = p-(e+k)-1 by omega]
    exact Nat.pow_le_pow_left (expansion_le_scale p M R) _

end Batch
end Erdos1083.PolarPeel32
