import Submission.ShearWindows
import Submission.TagLock

/-! # Density-preserving pivots for coincident polar profiles -/
namespace Erdos104.SamePivot
open Finset StrictSpokes StarLock PolarIntersection
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A common choice of mesh for all mark-pruning routines at density `1/J`. -/
theorem mesh {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) :
    ∃H:ℕ, 0<H ∧ (8*k*J)*H≤n ∧ n≤(16*k*J)*H := by
  let r := 8*k*J
  have hr : 0<r := by dsimp [r]; positivity
  have h0 : 1≤n/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [r] using hn)
  have htail : r≤r*(n/r) := by simpa only [mul_one] using Nat.mul_le_mul_left r h0
  have hmod := Nat.mod_lt n hr
  have hsum := Nat.mod_add_div n r
  exact ⟨n/r,h0,Nat.mul_div_le ..,by rw [show 16*k*J=2*r by dsimp [r]; ring,mul_assoc]; omega⟩

variable {I A B C F Γ : Type*}
variable [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

lemma density_deg {E:Finset I} (f:I→B) {n k H J:ℕ} (hJ:0<J)
    (hd:n^2≤J*E.card) (sz:(E.image f).card≤n) (mesh:(8*k*J)*H≤n) :
    2*(2*(2*(k*H)))*(E.image f).card≤E.card := by
  apply Nat.le_of_mul_le_mul_left (c:=J) _ hJ
  calc J*(2*(2*(2*(k*H)))*(E.image f).card) = ((8*k*J)*H)*(E.image f).card := by ring
       _ ≤ n*n := Nat.mul_le_mul mesh sz
       _ ≤ _ := by simpa only [pow_two] using hd

lemma dnonempty {n J : ℕ} {E:Finset I} (hn:0<n) (hd:n^2≤J*E.card) : E.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at hd
  exact hd.not_gt (pow_pos hn _)

lemma cap_swap {E:Finset I} {a:I→A} {b:I→B} {k:ℕ} (h:Cap E a b k) : Cap E b a k := by
  intro j i; simpa only [and_comm] using h i j

lemma gauge_cap {E:Finset I} {a:I→A} {b:I→B} {k:ℕ} (h:Cap E a b k) :
    TriangleGauge.cap E (fun e ↦ (a e,b e)) k := by
  rintro ⟨i,j⟩; simpa [Prod.mk.injEq] using h i j

def pcost (k J:ℕ) := J*(2*(16*k*J)^2)*3

/-- Many labels in each `b`-star lie on the lower weak tail of its pair distance. One
actual, globally fixed `c` pole sees the same join radius as the marked pair on many
marks. Orientations (including the equal-distance case) are thinned uniformly. -/
theorem pivot (E:Finset I) (b:I→B) (c:I→C) (y:B→F) (z:C→F) {k J n:ℕ}
    (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (hd:n^2≤J*E.card)
    (hb:(E.image b).card≤n) (hc:(E.image c).card≤n) (cb:Cap E c b k) :
    ∃p∈E.image c, ∃M⊆E, n^2≤pcost k J*M.card ∧
      (∀e∈M, max (v (y (b e)-z p)) (v (z (c e)-z p))=v (y (b e)-z (c e))) ∧
      ((∀e∈M,v (y (b e)-z p)=v (z (c e)-z p)) ∨
       (∀e∈M,v (z (c e)-z p)<v (y (b e)-z p)) ∨ (∀e∈M,v (y (b e)-z p)<v (z (c e)-z p))) := by
  classical
  obtain ⟨H,hH,lo,hi⟩ := mesh hk hJ hn
  let L := 16*k*J
  have nn : 0<n := lt_of_lt_of_le (by positivity : 0<8*k*J) hn
  let m (e:I) := v (y (b e)-z (c e))
  have dg := density_deg b hJ hd hb lo
  have dg' : 4*(k*H)*(E.image b).card≤E.card := (Nat.mul_le_mul_right _ (by omega : 4*(k*H)≤2*(2*(2*(k*H))))).trans dg
  obtain ⟨p,hp,p₂,hp₂,S,hS,keep,wit⟩ := weak_pivots E c b c m (dnonempty nn hd) hk hH cb cb (hc.trans hi) (hc.trans hi) dg'
  have hj (e) (he:e∈S) : max (v (y (b e)-z p)) (v (z (c e)-z p))=m e := by
    obtain ⟨i,hie,hi,hm⟩ := (wit e he).1
    have hbi := (mem_filter.mp hie).2
    have sb : v (y (b e)-z p)≤ m e := by simpa only [m,hi,hbi] using hm
    have sc : v (z (c e)-z p)≤ m e := (ultra v _ (y (b e)) _).trans (max_le ((v.map_sub_swap ..).le) sb)
    exact le_antisymm (max_le sb sc) ((ultra v _ (z p) _).trans_eq (congrArg (max _) (v.map_sub_swap ..)))
  let R (e:I) : Fin 3→Prop := ![v (y (b e)-z p)=v (z (c e)-z p),v (z (c e)-z p)<v (y (b e)-z p),v (y (b e)-z p)<v (z (c e)-z p)]
  obtain ⟨t,M,hM,cnt,hrel⟩ := TriangleGauge.choose_color S R (by
    intro e he; rcases lt_trichotomy (v (y (b e)-z p)) (v (z (c e)-z p)) with h|h|h
    · exact ⟨2,h⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩)
  refine ⟨p,hp,M,hM.trans hS,?_,fun e he ↦ hj e (hM he),?_⟩
  · simp only [Fintype.card_fin] at cnt
    exact hd.trans ((Nat.mul_le_mul_left J (keep.trans (Nat.mul_le_mul_left _ cnt))).trans_eq (by dsimp [pcost]; ring))
  · fin_cases t
    · exact Or.inl hrel
    · exact Or.inr (Or.inl hrel)
    · exact Or.inr (Or.inr hrel)

/-- Balanced pruning when a common statistic is owned separately by two labels. -/
theorem freeze {T:Type*} [LinearOrder T] (E:Finset I) (b:I→B) (c:I→C) (f:B→T) (g:C→T) {k J n:ℕ}
    (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (hd:n^2≤J*E.card) (hb:(E.image b).card≤n) (hc:(E.image c).card≤n)
    (bc:Cap E b c k) (eqv:∀e∈E,f (b e)=g (c e)) :
    ∃M⊆E, n^2≤(J*(2*(16*k*J)))*M.card ∧ ∃t, ∀e∈M,f (b e)=t := by
  obtain ⟨H,hH,lo,hi⟩ := mesh hk hJ hn
  have nn : 0<n := lt_of_lt_of_le (by positivity : 0<8*k*J) hn
  have d := density_deg c hJ hd hc lo
  obtain ⟨t,M,hM,hcnt,hval⟩ := common_level E b c f g (dnonempty nn hd) hH bc eqv (hb.trans hi)
    (show 2*(k*H)*(E.image c).card≤E.card from (Nat.mul_le_mul_right _ (by omega : 2*(k*H)≤2*(2*(2*(k*H))))).trans d)
  exact ⟨M,hM,hd.trans ((Nat.mul_le_mul_left _ hcnt).trans_eq (mul_assoc ..).symm),t,hval⟩

end Erdos104.SamePivot
