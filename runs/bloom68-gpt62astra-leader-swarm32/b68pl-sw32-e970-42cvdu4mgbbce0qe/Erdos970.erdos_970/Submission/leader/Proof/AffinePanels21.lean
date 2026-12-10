import Submission.Proof.PanelCRT21

/-! # Empirical moments of the actual affine short rows at sparse mask starts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Panel21

def tol (bs : List Bin) (N k : ℕ) (B D : ℝ) : ℝ :=
  (2*B*width bs D N)^k + (N*(B*families bs))^k *(2*N*(families bs*Real.exp (-D)))

lemma empirical_moment {c T : ℕ} [NeZero c] [NeZero T] {bs : List Bin}
    (π : Fin c → Template) (hc : ∀ b∈bs, ∀ q, c.Coprime (b.p q)) (hi : Inside bs) (hsep : Separated bs)
    (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ) {B : ℝ} {N : ℕ} (k : ℕ)
    (hB : 0≤B) (hu : ∀ x j, j∈S x → |u x j|≤B) (hN : ∀ x, S x⊆range N) {K D : ℝ}
    (hD : 1≤D) (h : Allowed K bs) (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ N*price bs) :
    avg (fun i : Fin T => |stat bs (S (Fin.ofNat c i)) (u (Fin.ofNat c i)) (labels (π (Fin.ofNat c i)) bs i)|^k) ≤
        (1 + (c:ℝ)*prodP bs/T)*tol bs N k B D := by
  let F := (fun (x : Fin c × Env bs) => |stat bs (S x.1) (u x.1) x.2|^k)
  have hpre := sampled_sum π hc hi hsep T F (by intro x; dsimp [F]; positivity)
  have hpost : avg (fun x => avg fun z => F (x,z)) ≤ tol bs N k B D := by
    rw [← avg_const (α:=Fin c) (tol ..)]; apply avg_le; intro x
    have hsc : ((S x).card:ℝ)≤N := by exact_mod_cast (card_range _ ▸ card_le_card (hN x))
    have hn := (one_le_families bs).trans' zero_le_one
    refine (interval_moment (u x) k hB (hu x) (hN x) hsep hD h hsize hr).trans ?_
    unfold tol; gcongr
  have ht : (0:ℝ) < T := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne T))
  change avg (fun i : Fin T => F (sample c bs π i)) ≤ _
  rw [avg,Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => F (sample c bs π i)),div_le_iff₀ ht]
  refine hpre.trans ((mul_le_mul_of_nonneg_left hpost (by positivity)).trans ?_)
  push_cast; field_simp; rfl

lemma empirical_catalog {c T : ℕ} [NeZero c] {bs : List Bin} (π : Fin c → Template)
    (hc : ∀ b∈bs, ∀ q, c.Coprime (b.p q)) (hi : Inside bs) (hsep : Separated bs)
    (S : Fin c→Finset ℕ) {N : ℕ} (hN : ∀ x, S x⊆range N) {K D : ℝ}
    (hD : 1≤D) (h : Allowed K bs) (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ N*price bs) :
    (((range T).filter (fun i => width bs D N < |drift bs (S (Fin.ofNat c i)) (labels (π (Fin.ofNat c i)) bs i)|)).card:ℝ) ≤
        (T+(c:ℝ)*prodP bs)*(families bs*Real.exp (-D)) := by
  let F := (fun (x : Fin c × Env bs) => if width bs D N < |drift bs (S x.1) x.2| then (1:ℝ) else 0)
  have hpre := sampled_sum π hc hi hsep T F (fun x => by dsimp [F]; split <;> positivity)
  have hpost : avg (fun x => avg fun z => F (x,z)) ≤ families bs * Real.exp (-D) := by
    rw [← avg_const (α:=Fin c) (families .. * _)]; apply avg_le; intro x
    exact on_interval (hN x) hsep hD h hsize hr
  have hh := hpre.trans (mul_le_mul_of_nonneg_left hpost (by positivity))
  simpa only [F,sample,sum_boole,Nat.cast_mul] using hh

/-- An arbitrary affine slot equation at a modulus, including integer
translations and arbitrary unit rescalings of both the slot and start. -/
structure Arc (p : ℕ) where
  r : ZMod p
  a : (ZMod p)ˣ
  l : (ZMod p)ˣ

def Arc.perm {p : ℕ} [NeZero p] (A : Arc p) : Equiv.Perm (Fin p) :=
  (ZMod.finEquiv p).toEquiv.trans <| A.a.mulLeft.trans <| (Equiv.subLeft A.r).trans <|
    (A.l⁻¹).mulLeft.trans (ZMod.finEquiv p).toEquiv.symm

def Arc.hit {p : ℕ} (A : Arc p) (i j : ℕ) : Prop := (A.a:ZMod p)*i + (A.l:ZMod p)*j = A.r

lemma Arc.perm_hit {p : ℕ} [NeZero p] (A : Arc p) (i j : ℕ) :
    j%p = (A.perm (Fin.ofNat p i)).val ↔ A.hit i j := by
  rw [show j%p = (Fin.ofNat p j).val by rfl,← Fin.ext_iff]
  simp only [Arc.perm,Equiv.trans_apply,Equiv.subLeft_apply,Units.mulLeft_apply, Equiv.eq_symm_apply]
  have hf (j : ℕ) : (ZMod.finEquiv p).toEquiv (Fin.ofNat p j) = (j:ZMod p) := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  rw [hf j,hf i]; unfold hit
  constructor
  · intro h; have hh := congrArg (fun x : ZMod p => (A.l:ZMod p)*x) h
    simp only [Units.mul_inv_cancel_left] at hh; linear_combination hh
  · intro h; rw [show A.r-(A.a:ZMod p)*i = (A.l:ZMod p)*j by linear_combination -h, Units.inv_mul_cancel_left]

end Erdos970.Panel21
