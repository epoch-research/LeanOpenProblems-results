import Submission.Proof.Focus127Targets

/-! # A single certified menu/line, with both kinds of physical matches -/
namespace Erdos970.Research.Focus127
open Finset Group127 LinePack125 Packet126 Real
open scoped Classical
noncomputable section

/-- Exact finite output. Membership in `support` keeps the same original
owner, line and record. In particular the slope-span and physical height
certificates are about the line that gets the target matches. -/
structure Focused (X : OwnerBox) (B : Bank) (menu : Menu) (τ : ℚ) (m R Y K : ℕ) (l : Line) : Prop where
  covered : l ∈ lineCover X B (glyph m R) menu τ
  certified : Certified X B (glyph m R) menu τ K m (R%m:ℕ) (fun p => (R:ZMod p)) l
  targets : sqrt Y < ((matchesIn B.Q R (l.physical m (R%m:ℕ))).card:ℝ)

theorem packet_line {T I : Finset ℕ} {ne : T.Nonempty} {pr : ∀ q ∈ T, q.Prime}
    {Y P m R r k G V S j : ℕ} {τ : ℚ} {δ : ℝ} {h : ℤ} (C : Rule r G V)
    (box : ∀ p ∈ I, P≤p ∧ p<2*P) (prime : ∀ p ∈ I, p.Prime) (mp : 0 < m)
    (hy : 1<Y) (lo : ∀ q ∈ T, Y≤q) (hi : ∀ q ∈ T, q≤2*Y) (sp : 0<S) (dt : 0<δ) (threshold : δ ≤ τ)
    (width : ∀ w ∈ catalogue r k G V, Width (Bank.uniform T ne pr) (w.menu C m h S τ) S)
    (fits : ∀ p ∈ I, ∃ w ∈ catalogue r k G V, Fits (Bank.uniform T ne pr) (glyph m R) (w.menu C m h S τ) τ p)
    (gap : 8*(S:ℝ)^2*(Nat.log Y (4*P^2):ℝ) < δ^3*T.card)
    (room : (2*Y)^j ≤ P) (loss : sqrt Y + Nat.log Y P + j ≤ (δ/2)*T.card)
    (rich : (catalogue r k G V).card*lineBudget S τ < I.card)
    (sieve : ((catalogue r k G V).card*lineBudget S τ : ℕ)* (2*P*((S:ℝ)/((δ/2)*Y))^j) < (I.card:ℝ)) :
    ∃ w ∈ catalogue r k G V, ∃ l : Line, Focused (ownerBox I P m R box) (Bank.uniform T ne pr)
      (w.menu C m h S τ) τ m R Y ((catalogue r k G V).card*lineBudget S τ) l := by
  let X := ownerBox I P m R box
  let B := Bank.uniform T ne pr
  let K := (catalogue r k G V).card*lineBudget S τ
  have tp : 0<(τ:ℝ) := dt.trans_le threshold
  have tq : 0<τ := by exact_mod_cast tp
  have pk : Packing X B S τ Y (1/(T.card:ℚ)) := by
    refine ⟨sp,tq,Bank.uniform_window ne pr hy lo,?_⟩
    change 8*(S:ℚ)^2*((Nat.log Y (4*P^2):ℕ)*(1/(T.card:ℚ))) < τ^3
    rw [mul_one_div,← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr ne.card_pos)]
    exact_mod_cast gap.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dt.le threshold 3) (Nat.cast_nonneg (α:=ℝ) _))
  have cp (w : Record r k G V) (_ : w ∈ catalogue r k G V) :=
    w.compatible (S:=S) (X:=X) (B:=B) (g:=glyph m R) C h tp (fun p _ => origin m R p)
      (fun p _ q _ _ => (show (((R%(p*m):ℕ):ℤ):ZMod q) + (p*m:ℕ)*glyph m R q p = (R:ZMod q) by simpa only [Int.cast_natCast] using glyph_physical m R p q))
  obtain ⟨w,hw,l,hl,hc⟩ := physical_line (rp:=fun p => (R:ZMod p)) pk width cp fits rich
    (show (0:ℤ)≤(R%m:ℕ) ∧ ((R%m:ℕ):ℤ) < m by exact ⟨by positivity,by exact_mod_cast Nat.mod_lt R mp⟩) prime
    (fun p _ => by simpa only [Int.cast_natCast,X,ownerBox] using owner_digit m R p)
  let J := support X B (glyph m R) (w.menu C m h S τ) τ l
  have sub : J ⊆ I := filter_subset ..
  have ⟨j2,cnt,ht,_,_,_⟩ := hc
  change 2≤J.card at j2; change I.card ≤ K*J.card at cnt
  have den : l.slope.den ≤ P := (Nat.le_mul_of_pos_left _ (by omega : 0<J.card-1)).trans ht.slope_den.le
  have big : 2*P*((S:ℝ)/((δ/2)*Y))^j < (J.card:ℝ) := by
    by_contra! hn
    exact sieve.not_ge ((by exact_mod_cast cnt : (I.card:ℝ) ≤ K*(J.card:ℝ)).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg K)))
  exact ⟨w,hw,l,hl,hc,target_forcing dt threshold (fun p hp => box p (sub hp)) hy lo hi (width w hw) den
    (fun p hp => (mem_filter.mp hp).2.2) (fun p hp => (mem_filter.mp hp).2.1) room loss big⟩

end
end Erdos970.Research.Focus127
