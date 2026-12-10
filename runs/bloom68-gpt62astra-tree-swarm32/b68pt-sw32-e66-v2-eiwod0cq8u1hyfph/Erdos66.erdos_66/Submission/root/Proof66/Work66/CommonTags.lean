import Submission.Proof66.Work66.Model
import Submission.Proof66.Work66.TagCurvature

/-! Reindex normalized root products by the common active slots of two ages. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout
open Finset
open scoped Classical BigOperators

/-- All and only common slots; unlike the bare `Ico (bot j) i` itself this
turns the entire normalized full-block kernel into the curvature kernel. -/
theorem active_inter_eq_Ico_common (L : Layout) {i j} (hij : i≤j) (hb : L.bot i≤L.bot j) :
    L.active i ∩ L.active j = Ico (L.bot j) i := by
  ext s
  simp only [active, mem_inter, mem_Ico]; omega

theorem active_prod_eq_common {K : Type*} [CommMonoid K]
    (L : Layout) {i j} (hij : i≤j) (hb : L.bot i≤L.bot j)
    (S : Finset ℕ) (hs : Ico (L.bot j) i ⊆ S) (f : ℕ → K) :
    (∏ s ∈ S, if s∈L.active i ∧ s∈L.active j then f s else 1) =
       ∏ s ∈ Ico (L.bot j) i, f s := by
  rw [←Finset.prod_filter]
  congr 1; ext s
  rw [mem_filter,←mem_inter,active_inter_eq_Ico_common L hij hb]
  exact and_iff_right_of_imp (fun h => hs h)

/-- A relative index enumerating the slots from the older archive `bot i`
through `j-1` also projects to the common-block product without multiplicity. -/
theorem active_prod_fin_eq_common {K : Type*} [CommMonoid K]
    (L : Layout) {i j} (hij : i≤j) (hb : L.bot i≤L.bot j) (f : ℕ → K) :
    (∏ u : Fin (j-L.bot i),
        if L.bot i+u.val∈L.active i ∧ L.bot i+u.val∈L.active j then f (L.bot i+u.val) else 1) =
       ∏ s ∈ Ico (L.bot j) i, f s := by
  let F (s : ℕ) := if s∈L.active i ∧ s∈L.active j then f s else 1
  change (∏ u : Fin (j-L.bot i), F (L.bot i+u.val)) = _
  rw [Fin.prod_univ_eq_prod_range (fun u => F (L.bot i+u)), ←Nat.Ico_zero_eq_range]
  rw [Finset.prod_Ico_add F, Nat.zero_add, Nat.sub_add_cancel ((L.bot_le i).trans hij)]
  exact active_prod_eq_common L hij hb _ (by intro s hs; simp only [mem_Ico] at *; omega) f

end E66.Layout

namespace E66.Layout
open Finset
open scoped Classical BigOperators

/-- With raw word labels used in a reflection of the larger archive width, the
flatness estimate on common root counts is exactly the prescribed signed
curvature sum. It is independent of the actual representatives of the labels. -/
theorem tag_sum_close_on_common (L : Layout) {i j : ℕ} (hij : i≤j)
    (hb : L.bot i≤L.bot j) (hJ : L.J i ∣ L.J j) (n : ℕ) (S : Finset (ℕ×ℕ))
    (hm : ∀ u v, (u,v)∈S ↔ u<L.J i ∧ v<L.J j ∧ (u+v)%L.J i=n%L.J i)
    (F : ℕ → ℕ×ℕ → ℝ) (X : ℕ → ℕ → ℝ) (err : ℝ)
    (hf : ∀ s ∈ Ico (L.bot j) i, ∃ e : ℕ → ℝ,
      (∀ H < L.J i+L.J j, |e H|≤1) ∧
      ∀ u<L.J i, ∀ v<L.J j, F s (u,v)=1 + X s u*X s v*e (u+v))
    (hcal : ∀ w : Finset ℕ, w ⊆ Ico (L.bot i) i → ∀ eta : ℕ → ℕ → ℝ,
      (∀ s∈w, ∀ H<L.J i+L.J j, |eta s H|≤1) →
      |(∑ z ∈ S, ∏ s ∈ w, (1+X s z.1*X s z.2*eta s (z.1+z.2)))-(L.J j:ℝ)|≤err*(L.J j:ℝ)) :
    |(∑ k : Fin (L.J j), ∏ h : Fin (j-L.bot i),
      if L.bot i+h.val∈L.active i ∧ L.bot i+h.val∈L.active j then
        F (L.bot i+h.val) (k.val%(L.J i),(n+L.J j-k.val)%L.J j) else 1)-(L.J j:ℝ)|≤err*(L.J j:ℝ) := by
  let w := Ico (L.bot j) i
  choose e he0 he1 using hf
  let eta (s H : ℕ) := if hs : s ∈ w then e s hs H else 0
  have hbound : ∀ s∈w, ∀ H<L.J i+L.J j, |eta s H|≤1 := by
    intro s hs H hH
    simpa [eta,hs] using he0 s hs H hH
  have hsub : w⊆Ico (L.bot i) i := by
    intro s hs; simp only [w,mem_Ico] at *; omega
  have h := hcal w hsub eta hbound
  have hsum : (∑ k : Fin (L.J j), ∏ h : Fin (j-L.bot i),
      if L.bot i+h.val∈L.active i ∧ L.bot i+h.val∈L.active j then
        F (L.bot i+h.val) (k.val%(L.J i),(n+L.J j-k.val)%L.J j) else 1) =
       ∑ z∈S, ∏ s∈w, (1+X s z.1*X s z.2*eta s (z.1+z.2)) := by
    calc
      _ = ∑ k : Fin (L.J j), ∏ s∈w, F s (k.val%L.J i,(n+L.J j-k.val)%L.J j) := by
        apply sum_congr rfl; intro k _; exact active_prod_fin_eq_common L hij hb (fun s => F s (k.val%L.J i,(n+L.J j-k.val)%L.J j))
      _ = ∑ z∈S, ∏ s∈w, F s z :=
        TagCurvature.sum_eq n (L.hJ _) hJ S hm (fun z => ∏ s∈w, F s z)
      _ = _ := by
        apply sum_congr rfl; rintro ⟨u,v⟩ hz
        have hz' := (hm ..).1 hz
        apply prod_congr rfl; intro s hs
        simpa only [eta,dif_pos hs] using he1 s hs u hz'.1 v hz'.2.1
  simpa only [hsum] using h

end E66.Layout
