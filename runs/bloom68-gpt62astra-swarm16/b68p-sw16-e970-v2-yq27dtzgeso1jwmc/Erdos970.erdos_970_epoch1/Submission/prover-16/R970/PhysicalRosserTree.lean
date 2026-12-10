import Submission.R970.PhysicalRosserPair

/-! # Finite ascending enumeration and the physical shell estimate -/
namespace PhysicalRosser
open Finset Real
noncomputable section

def mass (s : Finset ℕ) := ∑ p∈s, wt p
lemma mass_nn (s : Finset ℕ) : 0 ≤ mass s := sum_nonneg (fun p _ => wt_nn p)
lemma mass_mono {s t : Finset ℕ} (h : s⊆t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => wt_nn p)
lemma mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  have h := sum_union_inter (s₁:=s) (s₂:=t) (f:=wt)
  have := mass_nn (s∩t); unfold mass at *; linarith
lemma mass_biUnion (s : Finset ℕ) (g : ℕ → Finset ℕ) : mass (s.biUnion g) ≤ ∑ p∈s, mass (g p) := by
  induction s using Finset.induction with
  | empty => simp [mass]
  | @insert p s hp ih => rw [biUnion_insert,sum_insert hp]; exact (mass_union ..).trans (add_le_add_right ih _)

def joinS (s : Finset ℕ) (g : ℕ → Finset ℕ) := s.biUnion (fun p => (g p).image (p * ·))
lemma mem_joinS {s : Finset ℕ} {g : ℕ → Finset ℕ} {p n : ℕ} (hp : p∈s) (hn : n∈g p) :
    p*n ∈ joinS s g := mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hn⟩
lemma mass_joinS (s : Finset ℕ) (g : ℕ → Finset ℕ) :
    mass (joinS s g) ≤ ∑ p∈s, wt p*mass (g p) := by
  apply (mass_biUnion ..).trans (sum_le_sum ?_)
  intro p hp
  unfold mass; rw [mul_sum]
  apply (sum_image_le_of_nonneg (fun n _ => wt_nn n)).trans_eq
  apply sum_congr rfl; intro n hn; simp [wt, Nat.cast_mul, one_div, mul_inv_rev, mul_comm]

/-- In a physical pool every selected prime has logarithm ≤ `L/2`. -/
structure Pool (L : ℝ) where
  s : Finset ℕ
  prime : ∀ p∈s, p.Prime
  cap : ∀ p∈s, 2*b p ≤ L

variable {L : ℝ} (A : Pool L)
def term (Y : ℝ) (m : ℕ) := A.s.filter fun p => m<p ∧ L-Y≤b p ∧ b p≤L-Y+1
def outP (Y : ℝ) (m : ℕ) := A.s.filter fun p => m<p ∧ 2*b p≤L-Y ∧ b p≤Y
def inP (Y : ℝ) (p : ℕ) := A.s.filter fun q => p<q ∧ 2*b q≤Y+b p

def branches (Y : ℝ) (m : ℕ) (children : ℝ → ℕ → Finset ℕ) :=
  joinS (outP A Y m) fun p => joinS (inP A Y p) fun q => children (Y+b p+b q) q

def walks : ℕ → ℝ → ℕ → Finset ℕ
  | 0,Y,m => term A Y m
  | n+1,Y,m => term A Y m ∪ branches A Y m (walks n)

def C (B : Bins) := 32*(B.E+2)
lemma Cpos (B : Bins) : 0<C B := by unfold C; linarith [B.E1]

private lemma out_ok (Y : ℝ) (m p : ℕ) (hp : p ∈ outP A Y m) :
    m<p ∧ p.Prime ∧ 2*b p≤L-Y ∧ b p≤Y := by
  obtain ⟨h,h',hs⟩ := mem_filter.mp hp; exact ⟨h',A.prime _ h,hs⟩
private lemma in_ok (Y : ℝ) (p q : ℕ) (hq : q ∈ inP A Y p) : p<q ∧ q.Prime ∧ 2*b q≤Y+b p := by
  obtain ⟨h,h',hs⟩ := mem_filter.mp hq; exact ⟨h',A.prime _ h,hs⟩
private lemma term_ok (Y : ℝ) (m p : ℕ) (hp : p ∈ term A Y m) :
    m<p ∧ p.Prime ∧ L-Y≤b p ∧ b p≤L-Y+1 ∧ 2*b p≤L := by
  obtain ⟨h,h',h₁,h₂⟩ := mem_filter.mp hp; exact ⟨h',A.prime _ h,h₁,h₂,A.cap _ h⟩

private lemma branch_charge (B : Bins) (Y : ℝ) {m : ℕ} (hm : B.R ≤ m) (children : ℝ → ℕ → Finset ℕ)
    (ih : ∀ T q, B.R ≤ q → 3*b q ≤ T → L^2*mass (children T q) ≤ C B * W B T q) :
    L^2*mass (branches A Y m children) ≤ C B * (∑ p∈outP A Y m, wt p *
      ∑ q∈inP A Y p, wt q * W B (Y+b p+b q) q) := by
  apply (mul_le_mul_of_nonneg_left (mass_joinS ..) (sq_nonneg L)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum; intro p hp
  rw [mul_left_comm,mul_left_comm (C B)]
  apply mul_le_mul_of_nonneg_left _ (wt_nn p)
  apply (mul_le_mul_of_nonneg_left (mass_joinS ..) (sq_nonneg L)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum; intro q hq
  rw [mul_left_comm,mul_left_comm (C B)]
  have h := out_ok A Y m p hp; have g := in_ok A Y p q hq
  exact mul_le_mul_of_nonneg_left (ih _ q (by omega) (by linarith [g.2.2])) (wt_nn q)

theorem walks_budget (B : Bins) (n : ℕ) (Y : ℝ) (m : ℕ) (hm : B.R ≤ m) (hreg : 3*b m≤Y) :
    L^2 * mass (walks A n Y m) ≤ C B * W B Y m := by
  induction n generalizing Y m with
  | zero =>
    simpa [walks,mass,C] using pair_budget B (c:=fun _ => ∅) (s:=∅) hm hreg (by simp) (by simp) (term_ok A Y m)
  | succ n ih =>
    have hb := branch_charge A B Y hm (walks A n) ih
    have hc := pair_budget B hm hreg (out_ok A Y m) (fun p _ => in_ok A Y p) (term_ok A Y m)
    have hu := mul_le_mul_of_nonneg_left (mass_union (term A Y m) (branches A Y m (walks A n))) (sq_nonneg L)
    simp only [walks]; unfold mass C at *; linarith only [hu,hb,hc]

/-- An irregular starting state need not pay a terminal. Its first pair takes
it directly to a regular state. The estimate preserves the small root gap `H`. -/
theorem first_budget (B : Bins) (n : ℕ) {H Y : ℝ} {m : ℕ} (hm : B.R ≤ m) (hH : 0≤H) (hY : Y≤H+b m) :
    L^2*mass (branches A Y m (walks A n)) ≤ C B * (2*(H+2*B.E)^2/B.u m) := by
  rcases (outP A Y m).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [branches,joinS,h,mass]; have := Cpos B; have := B.upos hm; positivity
  have hb := out_ok A Y m p hp
  have hu := B.upos hm; have hl := B.lower m hm; have ht := B.upper m hm
  have hk : B.u m ≤ Y+B.E := by linarith [B.E1,(B.bmono hm hb.1.le).trans hb.2.2.2]
  have hpack := pair_pack B hm hk le_rfl (s:=outP A Y m) (c:=inP A Y) (fun p hp => by
    obtain ⟨h,hpr,_,h'⟩ := out_ok A Y m p hp
    exact ⟨h,hpr,by linarith [B.E1,B.lower p (hm.trans h.le)],h'⟩) (fun p _ => in_ok A Y p)
  have hz : P B (Y+B.E) (Y+B.E) = 0 := by simp [P,F,G]
  rw [hz,sub_zero] at hpack
  apply (branch_charge A B Y hm (walks A n) (walks_budget A B n)).trans
  apply mul_le_mul_of_nonneg_left _ (Cpos B).le
  apply (hpack.trans (coarse_budget B hm hk)).trans
  gcongr <;> linarith

/-- Products of zero, one, or two primes are handled with one common short box. -/
def shortP (B : Bins) (H : ℝ) := (A.s.filter fun p => B.R<p ∧ L/2-H≤b p) ∪
    (if L/2≤H then {1} else ∅)
def shortBox (B : Bins) (H : ℝ) := joinS (shortP A B H) fun _ => shortP A B H

def roughBox (B : Bins) (n : ℕ) (H : ℝ) := shortBox A B H ∪ branches A H B.R (walks A n) ∪
  joinS (A.s.filter (B.R < ·)) fun p => branches A (H+b p) p (walks A n)

/-- Width of a finite physical prime band, using only the first Mertens bins. -/
lemma band_width (B : Bins) {s : Finset ℕ} {a k : ℝ} (hak : a≤k)
    (hs : ∀ p∈s, B.R<p ∧ p.Prime ∧ a≤b p ∧ b p≤k) :
    ∑ p∈s, b p*wt p ≤ k-a+B.E+1 := by
  have H : ∑ p∈s, b p*wt p ≤ -(a-B.E-1) - (-k) := by
    apply pack (F:=fun x => -x) (lo:=fun p => B.u (p-1)) (hi:=B.u) (S:=k)
        (by linarith [B.E1]) le_rfl (fun _ h _ => neg_le_neg h)
    · intro p hp; obtain ⟨h,hp,hr,hr'⟩ := hs p hp
      have h0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
      have h1 : b p*wt p ≤ 1 := by simpa [b,wt,← div_eq_mul_inv] using (div_le_one₀ h0).2 (log_le_self h0.le)
      exact ⟨by linarith [B.jump p hp,B.upper p h.le],B.mono (Nat.sub_le ..),(B.lower p h.le).trans hr'⟩
    · intro i _ j _ h; exact B.mono (by omega)
    · intro p hp; linarith only [B.jump p (hs p hp).2.1]
  linarith

lemma shortP_budget (B : Bins) {H : ℝ} (hH : 0≤H) (hL : 0≤L) :
    L*mass (shortP A B H) ≤ 2*(1+H)*(H+B.E+2) := by
  let s := A.s.filter fun p => B.R<p ∧ L/2-H≤b p
  have hb := band_width B (s:=s) (a:=L/2-H) (k:=L/2) (by linarith) (fun p hp => by
    obtain ⟨h,hR,ht⟩ := mem_filter.mp hp; exact ⟨hR,A.prime _ h,ht,by linarith [A.cap p h]⟩)
  have hs : L*mass s ≤ (2*(1+H))*(∑ p∈s, b p*wt p) := by
    unfold mass; rw [mul_sum,mul_sum]; apply sum_le_sum; intro p hp
    obtain ⟨_,hR,ht⟩ := mem_filter.mp hp
    have h1 : 1≤b p := by linarith [B.bbig hR.le]
    have h := mul_le_mul_of_nonneg_left h1 hH
    have h2 : L ≤ 2*(1+H)*b p := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 (wt_nn p)
  have h' : L*mass (if L/2≤H then {1} else ∅) ≤ 2*H := by split_ifs <;> simp [mass,wt] <;> linarith
  have hu := mul_le_mul_of_nonneg_left (mass_union s (if L/2≤H then {1} else ∅)) hL
  change _ ≤ _ at hu; unfold shortP; dsimp only [s] at hu
  linarith only [hu,hs,h',mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(1+H))]

lemma roughBox_budget (B : Bins) (n : ℕ) {H : ℝ} (hH : 0≤H) (hL : 0≤L) :
    L^2*mass (roughBox A B n H) ≤ (2*(1+H)*(H+B.E+2))^2 +
          2*(C B)*(2*(H+2*B.E)^2/B.u B.R) := by
  let s := A.s.filter (B.R < ·)
  have hf := first_budget A B n (Y:=H) le_rfl hH (show H≤H+b B.R by linarith [B.bbig le_rfl])
  have he : L^2 * mass (joinS s (fun p => branches A (H+b p) p (walks A n))) ≤ C B*(2*(H+2*B.E)^2/B.u B.R) := by
    apply (mul_le_mul_of_nonneg_left (mass_joinS ..) (sq_nonneg L)).trans
    have hco : ∑ p∈s, wt p / B.u p ≤ 1/B.u B.R := by
      let k := B.u (max B.R (A.s.sup id))
      have hk : B.u B.R ≤ k := B.mono (le_max_left ..)
      have hp := recip_pack B le_rfl hk (s:=s) (fun p hp => by
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        exact ⟨hp,A.prime _ h,B.mono ((Finset.le_sup (f:=id) h).trans (le_max_right ..))⟩)
      have := one_div_nonneg.mpr ((B.upos le_rfl).trans_le hk).le; linarith
    rw [mul_sum]
    calc _ ≤ ∑ p∈s, (wt p/B.u p)*(C B*(2*(H+2*B.E)^2)) := by
              apply sum_le_sum; intro p hp
              have hR := (mem_filter.mp hp).2
              have hterm := mul_le_mul_of_nonneg_left (first_budget A B n hR.le hH (le_refl (H+b p))) (wt_nn p)
              convert hterm using 1 <;> ring
         _ = (∑ p∈s, wt p/B.u p) * _ := (sum_mul ..).symm
         _ ≤ (1/B.u B.R) * (C B*(2*(H+2*B.E)^2)) := mul_le_mul_of_nonneg_right hco (by have := Cpos B; positivity)
         _ = _ := by ring
  have hsh : L^2 * mass (shortBox A B H) ≤ (2*(1+H)*(H+B.E+2))^2 := by
    have hB := mass_joinS (shortP A B H) (fun _ => shortP A B H)
    rw [← sum_mul] at hB
    have h' := mul_le_mul_of_nonneg_left hB (sq_nonneg L)
    apply h'.trans
    change L^2*(mass (shortP A B H)*mass (shortP A B H)) ≤ _
    rw [← sq, ← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hL (mass_nn _)) (shortP_budget A B hH hL) 2
  have hu := mass_union (shortBox A B H) (branches A H B.R (walks A n))
  have hv := mass_union (shortBox A B H ∪ branches A H B.R (walks A n)) (joinS s fun p => branches A (H+b p) p (walks A n))
  change L^2 * mass (shortBox A B H ∪ branches A H B.R (walks A n) ∪ joinS s (fun p => branches A (H+b p) p (walks A n))) ≤ _
  linarith only [hsh,hf,he,mul_le_mul_of_nonneg_left hu (sq_nonneg L),mul_le_mul_of_nonneg_left hv (sq_nonneg L)]

end
end PhysicalRosser
