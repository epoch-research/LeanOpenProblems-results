import Submission.E713.RoundOrder
import Submission.E713.RoundCoset

/-!
# The three-consecutive-pair certificate

Rows are arbitrary finite sets of points; no graph or degree assumptions enter the
statement. A good pair has unchanged row cover after coset rounding and two witnesses
whose original rows meet in at most three points. Three consecutive good pairs on a
progression force its difference to have order at most three. This is a test on random
*pairs*, not on repeated coordinates of a medial quadruple.
-/

namespace E713.Round
open Finset
noncomputable section
variable {K R : Type*} [AddCommGroup K]

def cover (rows : R → Set K) (p : K × K) : Set R := {r | p.1 ∈ rows r ∧ p.2 ∈ rows r}

def CosetOrEmpty (U : Set K) : Prop := U = ∅ ∨ ∃ (g : K) (H : AddSubgroup K), ∀ x, x ∈ U ↔ x-g ∈ H

lemma coset_step {U : Set K} (hc : CosetOrEmpty U) (x h : K) :
    (x ∈ U ∧ x+h ∈ U) ↔ (x+h ∈ U ∧ x+h+h ∈ U) := by
  rcases hc with rfl | ⟨g,H,hh⟩
  · simp
  simp only [hh]
  constructor
  · intro ⟨ha,hb⟩; refine ⟨hb,?_⟩
    convert H.add_mem hb (H.sub_mem hb ha) using 1; abel
  · intro ⟨hb,hc⟩; refine ⟨?_,hb⟩
    convert H.sub_mem hb (H.sub_mem hc hb) using 1; abel

/-- Consecutive points of a progression are uniformly distributed ordered pairs. -/
def edge (k : ℕ) : K × K ≃ K × K where
  toFun p := (p.1+k • p.2,p.1+(k+1) • p.2)
  invFun p := (p.1-k • (p.2-p.1),p.2-p.1)
  left_inv := by
    rintro ⟨u,h⟩; simp only [succ_nsmul, ← add_assoc, add_sub_cancel_left]; ext <;> abel_nf
  right_inv := by
    rintro ⟨u,v⟩; simp only [succ_nsmul]; ext <;> abel_nf

lemma cover_edge_eq (new : R → Set K) (hc : ∀ r, CosetOrEmpty (new r)) (k : ℕ) (p : K × K) :
    cover new (edge k p) = cover new (edge (k+1) p) := by
  ext r
  change (_ ∈ new r ∧ _ ∈ new r) ↔ (_ ∈ new r ∧ _ ∈ new r)
  simpa only [edge, Equiv.coe_fn_mk, succ_nsmul, ← add_assoc] using
    coset_step (hc r) (p.1+k • p.2) p.2

variable [DecidableEq K]

/-- No control of the *maximum column degree* is required. The agreement here is
for a point pair's entire set of incident rows. -/
def GoodCover (old : R → Finset K) (new : R → Set K) (p : K × K) : Prop :=
  cover (fun r => ↑(old r)) p = cover new p ∧
    ∃ r s, r ∈ cover (fun i => ↑(old i)) p ∧ s ∈ cover (fun i => ↑(old i)) p ∧
      ((old r) ∩ (old s)).card ≤ 3

omit [DecidableEq K] in
lemma order_at_most_three {T : Finset K} (hT : T.card ≤ 3) {u h : K}
    (hx : ∀ i : Fin 4, u + i.val • h ∈ T) : addOrderOf h ≤ 3 := by
  by_contra! hh
  let f (i : Fin 4) : T := ⟨u+i.val • h,hx i⟩
  have hf : Function.Injective f := by
    intro i j he
    have h₁ : u+i.val • h = u+j.val • h := congrArg Subtype.val he
    apply Fin.ext
    apply nsmul_injOn_Iio_addOrderOf _ _ (add_left_cancel h₁) <;>
      change _ < addOrderOf h <;> omega
  have := Fintype.card_le_of_injective f hf; simp only [Fintype.card_fin, Fintype.card_coe] at this; omega

theorem order_of_three_edges (old : R → Finset K) (new : R → Set K) (hc : ∀ r, CosetOrEmpty (new r))
    (p : K × K) (h₀ : GoodCover old new (edge 0 p)) (h₁ : GoodCover old new (edge 1 p))
    (h₂ : GoodCover old new (edge 2 p)) : addOrderOf p.2 ≤ 3 := by
  let U (k : ℕ) := cover (fun r => ↑(old r)) (edge k p)
  have he₁ : U 0 = U 1 := h₀.1.trans ((cover_edge_eq new hc 0 p).trans h₁.1.symm)
  have he₂ : U 0 = U 2 := he₁.trans (h₁.1.trans ((cover_edge_eq new hc 1 p).trans h₂.1.symm))
  obtain ⟨r,s,hr,hs,hcap⟩ := h₀.2
  have hr₁ : r ∈ U 1 := he₁ ▸ hr; have hs₁ : s ∈ U 1 := he₁ ▸ hs
  have hr₂ : r ∈ U 2 := he₂ ▸ hr; have hs₂ : s ∈ U 2 := he₂ ▸ hs
  apply order_at_most_three hcap (u := p.1)
  intro i; fin_cases i
  · exact mem_inter.mpr ⟨hr.1,hs.1⟩
  · exact mem_inter.mpr ⟨hr.2,hs.2⟩
  · exact mem_inter.mpr ⟨hr₁.2,hs₁.2⟩
  · exact mem_inter.mpr ⟨hr₂.2,hs₂.2⟩

variable [Fintype K]

/-- Finite union bound, including all repeated and exceptional labels. -/
theorem cover_order_count (old : R → Finset K) (new : R → Set K) (hc : ∀ r, CosetOrEmpty (new r)) :
    Fintype.card K * loss (fun h : K => (2:ℕ) • h = 0 ∨ (3:ℕ) • h = 0) ≤
      3*loss (GoodCover old new) := by
  let P := GoodCover old new
  let L (h : K) := (2:ℕ) • h = 0 ∨ (3:ℕ) • h = 0
  have hd (p : K × K) (h : P (edge 0 p) ∧ P (edge 1 p) ∧ P (edge 2 p)) : L p.2 := by
    have hh := order_of_three_edges old new hc p h.1 h.2.1 h.2.2
    have hp := addOrderOf_pos p.2
    rcases (show addOrderOf p.2 = 1 ∨ addOrderOf p.2 = 2 ∨ addOrderOf p.2 = 3 by omega) with he | he | he
    · left; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp; simp [he]
    · left; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp; simp [he]
    · right; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp; simp [he]
  have hsum := (loss_mono hd).trans ((loss_and_le _ _).trans (Nat.add_le_add_left (loss_and_le _ _) _))
  rw [loss_comp_equiv (edge 0) P, loss_comp_equiv (edge 1) P, loss_comp_equiv (edge 2) P] at hsum
  rw [loss_prod] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  change Fintype.card K * loss L ≤ loss P + (loss P + loss P) at hsum
  change Fintype.card K * loss L ≤ 3*loss P; omega

/-- Order conclusion of §4 from the point-pair certificate and one row-size window. -/
theorem cover_ternary (old : R → Finset K) (new : R → Set K) (hc : ∀ r, CosetOrEmpty (new r))
    (hgood : 12*loss (GoodCover old new) < (Fintype.card K)^2)
    (H : AddSubgroup K) (lo : 2*Nat.card K < (Nat.card H)^2) (hi : (Nat.card H)^2 < 4*Nat.card K) :
    (∀ x : K, (3:ℕ) • x = 0) ∧ ∃ i j : ℕ, Nat.card H = 3^i ∧ Nat.card K = 3^j ∧ j+1 = 2*i := by
  apply ternary_order H lo hi; apply exponent_gap
  apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card K)
  nlinarith only [hgood, cover_order_count old new hc]

end
end E713.Round
