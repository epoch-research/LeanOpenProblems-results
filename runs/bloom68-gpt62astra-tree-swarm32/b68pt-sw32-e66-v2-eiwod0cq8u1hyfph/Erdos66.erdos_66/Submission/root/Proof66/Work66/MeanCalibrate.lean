import Submission.Proof66.Work66.MeanField
import Submission.Proof66.Work66.CommonTags

/-! Turn curvature-sum calibration over the common slots of two stages into
the signed relative-error bound on a full physical `WordQuery`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Radix.WordQuery
open Erdos66.SlotGuard Finset
open scoped Classical BigOperators

private def extendBit {depth : ℕ} (f : Fin depth → Bit) (n : ℕ) : Bit :=
  if h : n < depth then f ⟨n,h⟩ else 0

@[simp] private theorem extendBit_val {depth : ℕ} (f : Fin depth → Bit) (r : Fin depth) :
    extendBit f r.val=f r := by simp [extendBit,r.isLt]

theorem shift_sx_lt (q : WordQuery) (L : Layout) (k : ℕ) (e : Bit) : q.sx L k e < (q.slotAt L k).p :=
  Nat.mod_lt _ (Nat.zero_lt_one.trans (q.slotAt L k).hp)

theorem shift_sy_lt (q : WordQuery) (L : Layout) (k : ℕ) (e : Bit) : q.sy L k e < (q.slotAt L k).p :=
  Nat.mod_lt _ (Nat.zero_lt_one.trans (q.slotAt L k).hp)

/-- Calibrated powers/curvatures for a full selection of tags. The equations
on the query are discharged by unfolding `Layout.query`, using monotonicity
of the bottom indices and the two tag-width identities. -/
theorem countCell_full_abs_le (q : WordQuery) (L : Layout) {i j : ℕ} (hij : i≤j)
    (hb : L.bot i≤L.bot j) (hJ : L.J i ∣ L.J j)
    (hq0 : q.base=L.bot i) (hqd : q.depth=j-L.bot i) (hqJ : q.J=L.J j) (hqk : q.keep=univ)
    (hLOn : ∀ s, q.leftOn s ↔ s∈L.active i) (hROn : ∀ s, q.rightOn s ↔ s∈L.active j)
    (hLL : ∀ u, q.leftLabel u=u.val%L.J i)
    (hRL : ∀ u, q.rightLabel u=(q.t+q.J-u.val)%q.J)
    (S : Finset (ℕ×ℕ))
    (hm : ∀ u v, (u,v)∈S ↔ u<L.J i ∧ v<L.J j ∧ (u+v)%L.J i=q.t%L.J i)
    (X : ℕ → ℕ → ℝ) (err : ℝ)
    (hhash : ∀ s ∈ Ico (L.bot j) i, ∀ sx < (L.slot s).p, ∀ sy < (L.slot s).p, ∃ e : ℕ → ℝ,
      (∀ H<L.J i+L.J j, |e H|≤1) ∧ ∀ u<L.J i, ∀ v<L.J j,
        (((L.slot s).roots u v sx sy).card : ℝ) = 1+X s u*X s v*e (u+v))
    (hcal : ∀ w : Finset ℕ, w ⊆ Ico (L.bot i) i → ∀ eta : ℕ → ℕ → ℝ,
      (∀ s∈w, ∀ H<L.J i+L.J j, |eta s H|≤1) →
      |(∑ z ∈ S, ∏ s ∈ w, (1+X s z.1*X s z.2*eta s (z.1+z.2)))-(L.J j:ℝ)|≤err*(L.J j:ℝ))
    (cx cy : Fin q.depth → Bit) :
    |(∑ u : q.keep, ∏ k∈q.shared, (q.countCell L k.val u.val (cx k) (cy k) : ℝ)) - (q.J : ℝ)| ≤ err*(q.J:ℝ) := by
  let F (s : ℕ) (z : ℕ×ℕ) : ℝ := ((L.slot s).roots z.1 z.2
    (q.sx L (s-q.base) (extendBit cx (s-q.base))) (q.sy L (s-q.base) (extendBit cy (s-q.base)))).card
  have hf : ∀ s ∈ Ico (L.bot j) i, ∃ e : ℕ → ℝ,
      (∀ H < L.J i+L.J j, |e H|≤1) ∧
      ∀ u<L.J i, ∀ v<L.J j, F s (u,v)=1 + X s u*X s v*e (u+v) :=
    by
      intro s hs
      have hs0 : q.base ≤ s := by rw [hq0]; exact hb.trans (mem_Ico.mp hs).1
      have heq : q.base + (s-q.base) = s := Nat.add_sub_of_le hs0
      apply hhash s hs
      · simpa only [slotAt,heq] using q.shift_sx_lt L (s-q.base) (extendBit cx (s-q.base))
      · simpa only [slotAt,heq] using q.shift_sy_lt L (s-q.base) (extendBit cy (s-q.base))
  have h := L.tag_sum_close_on_common hij hb hJ q.t S hm F X err hf hcal
  have hc (u : Fin q.J) (k : Fin q.depth) :
    (q.countCell L k.val u (cx k) (cy k):ℝ) = F (q.base+k.val) (u.val%L.J i,(q.t+q.J-u.val)%q.J) := by
    simp only [countCell,slotAt,hLL,hRL,F,Nat.add_sub_cancel_left,extendBit_val]
  have hprod (u : Fin q.J) :
    (∏ k∈q.shared,(q.countCell L k.val u (cx k) (cy k) : ℝ)) =
      ∏ k : Fin (j-L.bot i), if L.bot i+k.val∈L.active i ∧ L.bot i+k.val∈L.active j then
        F (L.bot i+k.val) (u.val%L.J i,(q.t+q.J-u.val)%q.J) else 1 := by
    rw [shared,Finset.prod_filter]
    simp only [hLOn,hROn,hc,hq0]
    rw [hqd]
  let f (a : ℕ) := ∏ k : Fin (j-L.bot i), if L.bot i+k.val∈L.active i ∧ L.bot i+k.val∈L.active j then
        F (L.bot i+k.val) (a%L.J i,(q.t+q.J-a)%q.J) else 1
  have he : (∑ u : q.keep, ∏ k∈q.shared,(q.countCell L k.val u.val (cx k) (cy k) : ℝ)) =
      ∑ a ∈ range (L.J j), f a := by
    simp_rw [hprod]
    change (∑ u : q.keep, f u.val.val) = _
    calc
      _ = ∑ u∈q.keep, f u.val := q.keep.sum_attach (fun u => f u.val)
      _ = _ := by rw [hqk,Fin.sum_univ_eq_sum_range f,hqJ]
  rw [he]
  simp only [f,hqJ,←Fin.sum_univ_eq_sum_range]
  exact h

end E66.Radix.WordQuery
