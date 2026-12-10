import Submission.Proof.Amp29
import Submission.Proof.KeyCrt29
import Submission.Proof.Dyad27
import Submission.Proof.JoinClip28

/-! # A true retained low-mode Selberg bill is the signed clipped direct cell
The change of variable here preserves the direction of the two independent cofactor banks,
except for the exact transpose inside the direct box's displayed double sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.DirectBill29
open Finset HostFreeze29 Dyad27 Volume27 Ledger28
open scoped Classical
noncomputable section

/-- The actual per-address object, not an estimated or unconstrained data record. -/
def lowCell (C : Palette) (A B : Arm) (R : ℕ) (c : ℤ) (b : Rect) : ClipCell :=
  let z := shell b
  { w := offMod C z.g z.r z.E z.E'
    s := baseMod C z.g z.r * b.a 4 * b.a 5
    c := c
    a := fun m ↦ BankControl29.coeff C A z.j z.K (z.X R) z.E (b.a 4) m.toNat
    b := fun n ↦ BankControl29.coeff C B z.k z.K (z.X R) z.E' (b.a 5) n.toNat
    pref := shellPref z * axisPref b false
    B := Amp29.bankB (restBank C B z.k z.K (z.X R)) }

private theorem sum_nat_int {T : Type*} [AddCommMonoid T] (l r : ℕ) (F : ℤ → T) :
    (∑ n ∈ Ico l r, F (n:ℤ)) = ∑ z ∈ Ico (l : ℤ) (r : ℤ), F z := by
  apply sum_nbij' (fun n : ℕ ↦ (n:ℤ)) Int.toNat
  · intro n hn; simpa using hn
  · intro z hz; simp only [mem_Ico] at hz ⊢; omega
  · intro n _; simp
  · intro z hz; exact Int.toNat_of_nonneg ((Int.natCast_nonneg l).trans (mem_Ico.mp hz).1)
  · intros; rfl

private theorem axis_set (C : Palette) (A : Arm) (j K X E p i : ℕ) :
    clipped (restBank C A j K X) i A j K X E p =
    (Ico (2^i) (2*2^i)).filter (fun n ↦ n∈restBank C A j K X ∧ Slab A j K X E (p*n)) := by
  ext n
  rw [clipped,mem_filter,bins_iff_of_pos (fun a ha ↦ (restBank_on ha).1.1)]
  simp only [mem_filter,mem_Ico]; tauto

/-- Exact transport of a projected, clipped natural cofactor bank to the positive integer
index window. Outside the original bank the *coefficient*, not the site discrepancy, is zero. -/
theorem axis (C : Palette) (A : Arm) (j K X E p i : ℕ) (F : ℤ → ℝ) :
    (∑ n ∈ clipped (restBank C A j K X) i A j K X E p, weight n * F n) =
    ∑ m ∈ Ico ((2^i : ℕ) : ℤ) (2*((2^i : ℕ) : ℤ)),
      BankControl29.coeff C A j K X E p m.toNat * F m := by
  rw [axis_set, sum_filter]
  conv_rhs => rw [←Nat.cast_ofNat (R:=ℤ) (n:=2), ←Nat.cast_mul, ←sum_nat_int]
  apply sum_congr rfl
  intro n _
  simp only [Int.toNat_natCast,BankControl29.coeff,ite_mul,zero_mul]

/-- One f299 discrepancy, with arguments (`m` left, `n` right) preserved. -/
def atom (H v w s : ℕ) (A c : ℤ) (m n : ℤ) : ℝ :=
  ((ClipCount31.clipped A c v w ((s:ℤ)*n*m) H).card:ℝ) - (H:ℝ)/((w:ℝ)*s*n*m)

private lemma box_axis (C : Palette) (A B : Arm) (j k K X E E' p p' i h H v w s : ℕ) (a c : ℤ) :
    (∑ m ∈ clipped (restBank C A j K X) i A j K X E p,
      ∑ n ∈ clipped (restBank C B k K X) h B k K X E' p', weight m * weight n * atom H v w s a c m n) =
    box H v w s (2^i) (2^h) a c
      (fun m ↦ BankControl29.coeff C A j K X E p m.toNat)
      (fun n ↦ BankControl29.coeff C B k K X E' p' n.toNat) := by
  rw [sum_comm]
  simp_rw [show ∀ m n : ℕ, weight m * weight n * atom H v w s a c m n =
    weight n * (weight m * atom H v w s a c m n) by intros;ring, ←mul_sum]
  rw [axis C B k K X E' p' h (fun n ↦ ∑ m ∈ clipped (restBank C A j K X) i A j K X E p,
    weight m * atom H v w s a c m n)]
  apply sum_congr rfl
  intro n _
  apply congrArg _
  exact axis C A j K X E p i (fun m ↦ atom H v w s a c m n)

private theorem atom_eq {M v H w s m n : ℕ} {a c : ℤ} {P : Finset ℕ} {F : Set ℕ}
    (data : CRT23.Data v a c P F) (L : CRT23.Lift M v a c P F) (hv : 0<v)
    (legal : KeyCrt29.Legal P F v w (s*n*m) M) :
    Masked23.clippedErr 1 H (CRT23.anchor 1 a v) (w*(s*n*m)) L.c = atom H v w s a c m n := by
  rw [legal.clipped data L hv, atom]
  have hh : ((Ioc 0 (H:ℤ)).filter (fun x ↦ (w:ℤ) ∣ x-c ∧ ((s*n*m:ℕ):ℤ) ∣ v*x-a ∧ (v:ℤ)*x≠a)) =
      ClipCount31.clipped a c v w ((s:ℤ)*n*m) H := by
    ext x
    simp only [ClipCount31.clipped,mem_filter, Nat.cast_mul]
    exact and_congr_right' (and_congr_left' ⟨fun q ↦ (Int.modEq_iff_dvd.2 q).symm, fun q ↦ q.symm.dvd⟩)
  rw [hh]
  push_cast
  congr 2; ring

/-- On every occupied low address, the true signed frozen Selberg bill is literally
`ClipCell.value` at the two (ordered) cofactor level counters. This includes the
clipped actual count and the **unclipped** independent-model subtraction. -/
theorem low_bill_value {P : Finset ℕ} {C : Palette} {A B : Arm} {a c : ℤ}
    {v H R M : ℕ} (data : CRT23.Data v a c P C.F) (L : CRT23.Lift M v a c P C.F)
    (hv : 0<v) (hR : R^2≤M) (hA : A.allowed ⊆ (P:Set ℕ)) (hB : B.allowed ⊆ (P:Set ℕ))
    {J K : ℕ} {G : Finset (ℕ × ℕ)} {mode : Shell → Bool} {b : Rect}
    (hb : b∈occupied C A B R J K G mode) (hm : mode (shell b)=false) :
    bill C A B R mode (fun q ↦ Masked23.clippedErr 1 H (CRT23.anchor 1 a v) q L.c) b =
       (lowCell C A B R c b).value H v a (b.h 0,b.h 1) := by
  let z := shell b
  let w := offMod C z.g z.r z.E z.E'
  let s := baseMod C z.g z.r * b.a 4 * b.a 5
  obtain ⟨hsh,hact⟩ := mem_occupied.mp hb
  rw [hm] at hact
  obtain ⟨_,_,_,he,he'⟩ := mem_shells.mp hsh
  obtain ⟨p,_,p',_,_,_,h1,h2,_,_,_,hp,hp',_⟩ := low_witness hact
  have leftTag : b.a 4 ∈ tagBank C A z.j z.K := hp ▸ h1.1
  have rightTag : b.a 5 ∈ tagBank C B z.k z.K := hp' ▸ h2.1
  rw [bill, hm, low_product]
  change shellPref z * axisPref b false * _ = (shellPref z * axisPref b false) *
    box H v w s (2^b.h 0) (2^b.h 1) a c _ _
  apply congrArg _
  refine Eq.trans ?_ (box_axis C A B z.j z.k z.K (z.X R) z.E z.E' (b.a 4) (b.a 5)
    (b.h 0) (b.h 1) H v w s a c)
  apply sum_congr rfl
  intro m hleft
  apply sum_congr rfl
  intro n hright
  apply congrArg _
  obtain ⟨hbL,hsL⟩ := mem_filter.mp hleft
  obtain ⟨hbR,hsR⟩ := mem_filter.mp hright
  have hpair : (b.a 4,m) ∈ pairBank C A z.j z.K (z.X R) z.E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨leftTag,(mem_filter.mp hbL).1⟩,hsL⟩
  have hpair' : (b.a 5,n) ∈ pairBank C B z.k z.K (z.X R) z.E' :=
    mem_filter.mpr ⟨mem_product.mpr ⟨rightTag,(mem_filter.mp hbR).1⟩,hsR⟩
  have hL := KeyCrt29.pair_legal data hA hB hR he he' hpair hpair'
  have eqM : matchMod C z.g z.r (b.a 4) m (b.a 5) n = s*n*m := by
    dsimp only [matchMod,s]; ac_rfl
  change Masked23.clippedErr 1 H (CRT23.anchor 1 a v)
    (w * matchMod C z.g z.r (b.a 4) m (b.a 5) n) L.c = _
  change KeyCrt29.Legal P C.F v w (matchMod C z.g z.r (b.a 4) m (b.a 5) n) M at hL
  rw [eqM] at hL ⊢
  exact atom_eq data L hv hL

end
end Erdos970.DirectBill29
#print axioms Erdos970.DirectBill29.low_bill_value
