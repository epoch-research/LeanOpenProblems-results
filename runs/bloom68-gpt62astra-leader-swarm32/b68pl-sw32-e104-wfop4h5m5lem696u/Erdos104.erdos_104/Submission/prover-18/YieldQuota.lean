import Submission.TangentRun

/-! # Elimination of the finite marked extraction alternatives

Elementary quantified interface: only the two threshold functions depend
on the family of realizations. Subsets, rosters and charts are all genuine. -/
namespace Erdos104.YieldQuota
open Finset PreparedAlternative ShearDirections TagLock
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)

def Bdd (root:Finset I) (a:I→A) (b:I→B) (c:I→C) (Test:Finset I→Prop) (j N:ℕ) :=
  ∀S⊆root,Test S → ∀n:ℕ,N≤n → width S a b c≤n → j*S.card≤n^2

structure Budget (E:Finset I) (a:I→A) (b:I→B) (c:I→C) (tV tG:ℕ→ℕ) : Prop where
  lines : ∀j:ℕ,Bdd E a b c (fun S ↦ Transverse v S a b c) j (tV j)
  group : ∀j:ℕ,Bdd E a b c (fun S ↦ Tags Γ S a b c) j (tG j)

lemma Budget.restrict {E M:Finset I} {a:I→A} {b:I→B} {c:I→C} {tV tG:ℕ→ℕ} (q:Budget v E a b c tV tG) (sub:M⊆E) : Budget v M a b c tV tG :=
  ⟨fun j U hU ↦ q.lines j U (hU.trans sub),fun j U hU ↦ q.group j U (hU.trans sub)⟩

lemma width_le {E M:Finset I} (a:I→A) (b:I→B) (c:I→C) (sub:M⊆E) : width M a b c ≤ width E a b c :=
  max_le_max (card_le_card (image_subset_image sub)) (max_le_max (card_le_card (image_subset_image sub)) (card_le_card (image_subset_image sub)))

def cutAt (Q:ℕ) (tV:ℕ→ℕ) := tV (Q+1)
def groupPrec (Q:ℕ) (tV:ℕ→ℕ) := Q*(cutAt Q tV+1)^3+1
def enough (Q:ℕ) (tV tG:ℕ→ℕ) := max (cutAt Q tV+1) (tG (groupPrec Q tV))

/-- Use the larger of the cutoff and the child's actual width as its
ambient size in the small-`o` estimate. Thus the cutoff is not a new
parameter in the density constant of the transverse branch. -/
lemma eliminate {E:Finset I} (a:I→A) (b:I→B) (c:I→C) (Q n:ℕ) {tV tG:ℕ→ℕ} (q:Budget v E a b c tV tG)
    (hn:enough Q tV tG≤n) (wn:width E a b c≤n) : ¬Yield v Q n (cutAt Q tV) E a b c := by
  rintro ⟨M,hM,⟨big,sz,t⟩|⟨den,t⟩⟩
  · let w' := max (cutAt Q tV) (width M a b c)
    have bound := q.lines (Q+1) M hM t w' (le_max_left ..) (le_max_right ..)
    have lim : w'^2≤Q*M.card := by
      rcases le_total (cutAt Q tV) (width M a b c) with small|large
      · simpa only [w',max_eq_right small] using sz
      · simpa only [w',max_eq_left large] using big.le
    have more := bound.trans lim
    rw [Nat.add_mul,one_mul] at more
    have empty : M.card=0 := by omega
    rw [empty,mul_zero] at big; omega
  · have nn : 0<n := Nat.zero_lt_of_lt ((Nat.lt_succ_self _).trans_le ((le_max_left ..).trans hn))
    have more := (q.group (groupPrec Q tV) M hM t n ((le_max_right ..).trans hn) ((width_le a b c hM).trans wn)).trans den
    dsimp only [groupPrec] at more
    rw [Nat.add_mul,one_mul] at more
    have empty : M.card=0 := by omega
    rw [empty,mul_zero] at den; exact den.not_gt (pow_pos nn _)

end Erdos104.YieldQuota
