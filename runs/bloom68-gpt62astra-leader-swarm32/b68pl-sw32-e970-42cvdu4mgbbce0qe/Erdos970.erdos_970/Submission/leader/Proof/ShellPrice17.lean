import Submission.Proof.Present17
import Submission.Proof.Meso17
/-! Cardinal-density price normalization for weighted modular line witnesses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ShellPrice17
open Finset Filter Curve17 Present17
open scoped Topology
noncomputable section

def theta (Q:Finset ℕ) : ℝ := ∑ p∈Q, Real.log p

def degree (h L:ℕ) : ℕ := 64*h*(L+1)

def anchors (h L:ℕ) : ℕ := 32*h*(L+1)*degree h L

lemma anchors_spec {h L:ℕ} (hh:0 < h) : 0 < anchors h L ∧ 2*anchors h L ≤ (degree h L+1)^2 := by
  have eq : 2*anchors h L=(degree h L)^2 := by unfold anchors degree; ring
  refine ⟨by unfold anchors degree; positivity,?_⟩
  rw [eq]; exact Nat.pow_le_pow_left (by omega) _

lemma coef_price {h L:ℕ} (hh:0 < h) : 8*h*L*(2*degree h L+1) ≤ anchors h L+1 := by
  have ha : 0 < degree h L := by unfold degree; positivity
  have ha' : 1 ≤ degree h L := ha
  unfold anchors
  nlinarith [Nat.mul_le_mul_left (h*L) ha', Nat.zero_le (h*degree h L)]

lemma norm_price (D N:ℕ) (n1:1≤N) :
    Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2) ≤ 4*(D+1:ℝ)*(1+Real.log (N:ℝ)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have d0 := Nat.cast_nonneg (α:=ℝ) D
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (show 0 < (D:ℝ)+1 by positivity),Real.log_natCast_nonneg N]

/-- Prime cardinality and logarithmic weight are comparable in a shell. -/
lemma card_to_log {Q A:Finset ℕ} {R h:ℕ} (r8:8≤R)
    (bounds:∀p∈Q,R ≤ p ∧ p≤8*R) (sub:A⊆Q) (pop:Q.card ≤ h*A.card) :
    theta Q ≤ 2*(h:ℝ)*theta A := by
  have r : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have log0 : 0 ≤ Real.log (R:ℝ) := Real.log_natCast_nonneg _
  have lo : A.card * Real.log (R:ℝ) ≤ theta A := by
    simpa only [theta,sum_const,nsmul_eq_mul] using (sum_le_sum (s:=A) (fun p hp=>Real.log_le_log r
      (by exact_mod_cast (bounds p (sub hp)).1) : ∀p∈A, Real.log (R:ℝ) ≤ Real.log (p:ℝ)))
  have hi : theta Q ≤ Q.card * (2*Real.log (R:ℝ)) := by
    have H (p) (hp:p∈Q) : Real.log (p:ℝ)≤2*Real.log (R:ℝ) := by
      have p0 := lt_of_lt_of_le r (by exact_mod_cast (bounds p hp).1 : (R:ℝ)≤p)
      apply (Real.log_le_log p0 (by exact_mod_cast ((bounds p hp).2.trans (Nat.mul_le_mul_right R r8)) : (p:ℝ)≤R*R)).trans
      rw [Real.log_mul r.ne' r.ne']; ring_nf; rfl
    simpa only [theta,sum_const,nsmul_eq_mul] using sum_le_sum (s:=Q) H
  refine hi.trans ?_
  have pc : (Q.card:ℝ) ≤ h*A.card := by exact_mod_cast pop
  nlinarith only [mul_le_mul_of_nonneg_right pc log0,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) h)]

/-- A single interval-length inequality suffices for all weighted price assumptions. -/
lemma prices (N h L:ℕ) (n1:1≤N) (hh:0 < h) (Q:Finset ℕ) (cat:ℕ→Finset ℕ)
    (cap:∀p∈Q,(cat p).card≤L) (fund:32*(h:ℝ)*(degree h L+1)*(1+Real.log (N:ℝ)) ≤ theta Q) :
    let D:=degree h L
    let k:=anchors h L
    let T:=theta Q/(2*h)
    Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2) < T ∧
      2*(∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p) ≤
      (k+1:ℝ)*(T-Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2)) := by
  let D:=degree h L
  let k:=anchors h L
  let norm:=Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2)
  let x:=theta Q
  let T:=x/(2*h)
  change norm < T ∧ 2*(∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p) ≤ (k+1:ℝ)*(T-norm)
  have r : 0 < (h:ℝ) := by exact_mod_cast hh
  have f: 32*(h:ℝ)*(D+1)*(1+Real.log (N:ℝ)) ≤ x := fund
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) f
  have n : 4*(h:ℝ)*norm ≤ x := by
    calc _ ≤ 4*(h:ℝ)*(4*(D+1:ℝ)*(1+Real.log (N:ℝ))) := mul_le_mul_of_nonneg_left (norm_price D N n1) (by positivity)
         _ ≤ _ := by nlinarith only [f,mul_nonneg (mul_nonneg r.le (show 0 ≤ (D+1:ℝ) by positivity)) (show 0≤1+Real.log (N:ℝ) by positivity)]
  have g : x/(4*h) ≤ T-norm := by
    dsimp only [T]; rw [le_sub_comm,show x/(2*h)-x/(4*h)=x/(4*h) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]; linarith only [n]
  have cost: (∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p) ≤ (L:ℝ)*(2*D+1)*x := by
    dsimp only [x,theta]; rw [mul_sum]
    apply sum_le_sum; intro p hp
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast cap p hp : ((cat p).card:ℝ)≤L) (show 0≤(2*D+1:ℝ) by positivity)
    exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)
  refine ⟨by linarith only [lt_of_lt_of_le (by positivity : 0 < x/(4*h)) g],?_⟩
  apply (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left g (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ck : 8*(h:ℝ)*L*(2*D+1) ≤ (k+1:ℝ) := by exact_mod_cast coef_price (L:=L) hh
  nlinarith only [mul_le_mul_of_nonneg_right ck x0.le]


def radius (i:ℕ):ℕ := 2*16^i

lemma shell_price {i:ℕ} (hi:15 ≤ i) : (radius i:ℝ) ≤ theta (Meso17.shell i) := by
  have b : 10^9≤4^i := (by decide : 10^9≤4^15).trans (Nat.pow_le_pow_right (by decide) hi)
  have h := Meso17.theta_shell b
  have e : (((4:ℕ)^i:ℕ):ℝ)^2=16^i := by push_cast; rw [←pow_mul,Nat.mul_comm i 2,pow_mul]; norm_num
  rw [e] at h; simpa only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,theta,Meso17.shell] using h

/-- The output of the integer catalog, bundled with one conservative bound for all exceptions. -/
structure Output (S:Finset Pt) (h L m N B:ℕ) where
  hosts : Finset Form
  count : hosts.card ≤ (Nat.log 2 S.card+1)*(degree h L)^2
  bounded : ∀F∈hosts,Bounded m N F
  exceptional : (leftOver S hosts).card ≤
    2*(anchors h L+degree h L+144*(degree h L)^2*(1+2*degree h L)*(degree h L+1)*B^2) +
      (Nat.log 2 S.card+1)*(degree h L)^2*(m-1)

/-- On one true Chebyshev shell, a plain cardinal fraction of actual offset witnesses per
point suffices. The per-q lists and the chosen offsets need not agree even at two rows. -/
theorem present_shell {i h L m N B:ℕ} (hi:15 ≤ i) (hh:0 < h) (hm:0 < m)
    (hB:10^9≤B) (dB:degree h L≤B) (nB:N≤B^3) (n1:1≤N)
    (fund:32*(h:ℝ)*(degree h L+1)*(1+Real.log (N:ℝ)) ≤ radius i)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst:Pt→ℤ) (S:Set Pt)) (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (tag:ℕ→Pt→ℕ) (cat:ℕ→Finset ℕ) (r:(p:ℕ)→ZMod p)
    (cap:∀p∈Meso17.shell i,(cat p).card ≤ L)
    (obs:∀p∈Meso17.shell i,∀s∈S,tag p s∈cat p → (s.2:ZMod p)=r p-(tag p s:ZMod p)*s.1)
    (hit:∀s∈S,(Meso17.shell i).card ≤ h*((Meso17.shell i).filter (fun p=>tag p s∈cat p)).card) :
    Nonempty (Output S h L m N B) := by
  classical
  have hh':0 < (h:ℝ) := by exact_mod_cast hh
  have r8 : 8≤radius i := by
    have e : 16^1 ≤ 16^i := Nat.pow_le_pow_right (by decide) (by omega)
    unfold radius; omega
  have rb : ∀p∈Meso17.shell i,radius i≤p ∧ p≤8*radius i := by
    intro p hp
    obtain ⟨_,a,b⟩:=Meso17.shell_info hp
    refine ⟨a.le,?_⟩; rw [pow_succ] at b; dsimp [radius]; omega
  have ff:=prices N h L n1 hh (Meso17.shell i) cat cap (fund.trans (shell_price hi))
  obtain ⟨W,hc,hb,he⟩:=present_witness hB dB nB n1 (anchors_spec (L:=L) hh).1
    (anchors_spec (L:=L) hh).2 hm S hx box (Meso17.shell i) (fun p hp=>(Meso17.shell_info hp).1) tag cat r obs
    (theta (Meso17.shell i)/(2*h)) (fun s hs=>by
      rw [div_le_iff₀ (by positivity), mul_comm]
      have c:=card_to_log r8 rb (filter_subset (fun p=>tag p s∈cat p) (Meso17.shell i)) (hit s hs)
      simpa only [theta,sum_filter] using c) ff.1 ff.2
  exact ⟨⟨W,hc,hb,he⟩⟩

end
end Erdos970.ShellPrice17
