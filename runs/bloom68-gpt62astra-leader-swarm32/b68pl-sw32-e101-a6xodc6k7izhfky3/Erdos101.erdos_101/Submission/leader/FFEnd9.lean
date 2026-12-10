import Submission.SieveGlue9
import Submission.RRAnyPlace16

/-! FFEnd9. -/

namespace Erdos101.FFEnd9
noncomputable section
open Erdos101.HeightContact9 Erdos101.CurvePlace9 Erdos101.HeightFork9 Erdos101.SieveGlue9
open TauCeti TauCeti.AlgebraicGeometry Matrix Finset
open scoped Classical Matrix WithZero

structure Arrows (F A E J : Type*) [Field F] (d : ℕ) where
  x : A → Fin d → F
  nonzero : ∀ a, x a ≠ 0
  pairs : ∀ a b, a ≠ b → wedge (x a) (x b) ≠ 0
  host : E → J
  src : E → A
  tgt : E → A
  tag : E → A
  g : E → Fˣ
  c : E → Fˣ
  rel : ∀ e, x (tag e) = (c e : F) • (x (src e) - (g e : F) • x (tgt e))
  st : ∀ e, src e ≠ tgt e
  sb : ∀ e, src e ≠ tag e
  tb : ∀ e, tgt e ≠ tag e

variable {k F A E J : Type*} [Field k] [Field F] [Algebra k F] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype E] [DecidableEq E] [DecidableEq J] {d : ℕ} [Nonempty (Fin d)]

abbrev cap (A : Type*) [Fintype A] := (Fintype.card A)^2

def poleH (hF : IsFunctionField k F) (g : Fˣ) : ℕ := (Divisor.degree (Divisor.poles hF g)).toNat

def switched (hF : IsFunctionField k F) (S : Arrows F A E J d) (u : A → Fˣ) (e : E) : ℕ :=
  poleH hF (u (S.src e) * S.g e / u (S.tgt e))

def Redraw (hF : IsFunctionField k F) (S : Arrows F A E J d) (H R K L : ℕ) : Prop :=
  ∀ u : A → Fˣ, ∀ s, L * ((univ.filter (fun e => s < switched hF S u e)).image S.host).card ≤ cap A → H ≤ R*(s+K)

structure Loads (S : Arrows F A E J d) (C : ℕ) : Prop where
  first : ∀ z : A×A, (univ.filter fun e => (S.src e,S.tag e) = z).card ≤ C
  second : ∀ z : A×A, (univ.filter fun e => (S.tgt e,S.tag e) = z).card ≤ C

structure Loops (S : Arrows F A E J d) (W : Type*) (I : W → Type*) [Fintype W] [∀ w, Fintype (I w)]
    (B T : ℕ) where
  edge : ∀ w, I w → E
  rot : ∀ w, Equiv.Perm (I w)
  closed : ∀ w i, S.tgt (edge w i) = S.src (edge w (rot w i))
  trans : ∀ w, Transcendental k ((∏ i, S.g (edge w i) : Fˣ) : F)
  used : ∀ e, (univ.filter fun (p : Σ w, I w) => edge p.1 p.2 = e).card ≤ T
  many : cap A ≤ B * Fintype.card W

def forkK (C B T G R K L : ℕ) : ℕ := let B' := B*T*(2*C); R*L*(G*C*B'+2*C) + (R*K+1)*B'

theorem lower (hF : IsFunctionField k F) (p₀ : Place k F) (S : Arrows F A E J d)
    {W : Type*} [Fintype W] {I : W → Type*} [∀ w, Fintype (I w)] {B T C H R K L : ℕ}
    (loops : Loops (k:=k) S W I B T) (ld : Loads S C) (redraw : Redraw hF S H R K L)
    (U V : Place k F → Matrix (Fin d) (Fin d) F) (hu : ∀ p, V p * U p = 1)
    (hfin : {p | vop p (U p) * vop p (V p) ≠ 1}.Finite) :
    ∃ P : Finset (Place k F), cap A * (H+1) ≤ forkK C B T (genus k F + p₀.degree) R K L *
      ∑ q, ∑ a, ∑ p ∈ P, p.degree * frameCost S.x U q p a := by
  classical
  obtain ⟨M,P,hD⟩ := charge hF S.x (Classical.arbitrary A) S.nonzero S.src S.tgt S.tag S.g S.c S.rel S.sb S.tb
    (fun e => S.pairs _ _ (S.st e)) U V hu hfin C ld.first ld.second
  let Q := ∑ q, ∑ a, ∑ p ∈ P, p.degree * frameCost S.x U q p a
  let D e := err hF M (S.src e) (S.tgt e) (S.g e)
  let G := genus k F + p₀.degree
  change ∑e,D e ≤ 2 * C * Q at hD
  have hw := witnesses hF M S.src S.tgt S.g loops.edge loops.rot loops.closed loops.trans T loops.used
  change 2*Fintype.card W ≤ T * ∑e,D e at hw
  have hn : cap A ≤ (B*T*(2*C))*Q := calc
    cap A ≤ B*Fintype.card W := loops.many
    _ ≤ B*(T*(∑e,D e)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ B*(T*(2*C*Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
    _ = _ := by ring
  have hv := bounded_uses univ (fun e => (S.src e,S.tag e)) C ld.first (fun _ => 1)
  have he : Fintype.card E ≤ C * cap A := by simpa [cap,pow_two] using hv
  obtain ⟨u,au⟩ := RRAnyPlace16.switch hF p₀ M
  have ea (e:E) : switched hF S u e ≤ G + D e := by
    have h := au (S.src e) (S.tgt e) (S.g e)
    rw [RRSwitch16.mass] at h
    change (Divisor.degree (Divisor.poles hF _)).toNat ≤ _
    dsimp only [G,D,err]
    omega
  have tot : ∑e,switched hF S u e ≤ (G*C) * cap A + 2*C*Q := calc
    _ ≤ ∑e,(G+D e) := sum_le_sum fun e _ => ea e
    _ = G*Fintype.card E + ∑e,D e := by simp [sum_add_distrib,mul_comm]
    _ ≤ G*(C*cap A) + 2*C*Q := add_le_add (Nat.mul_le_mul_left _ he) hD
    _ = _ := by ring
  have ha : 0 < cap A := pow_pos Fintype.card_pos _
  exact ⟨P,relative_cost_lower S.host (switched hF S u) _ _ _ _ _ _ _ _ _ ha hn tot (redraw u)⟩

theorem forbidden {k₀ : Type*} [Field k₀] [Infinite k₀] [Algebra k₀ k] [Algebra k₀ F] [IsScalarTower k₀ k F]
    [Nontrivial (Fin d)] (si : SieveEstimate k F A) (hF : IsFunctionField k F) (hc : IsIntegrallyClosedIn k F)
    (p₀ : Place k F) (S : Arrows F A E J d) {W : Type*} [Fintype W] {I : W → Type*} [∀ w,Fintype (I w)]
    {B T C H R K L : ℕ} (loops : Loops (k:=k) S W I B T) (ld : Loads S C) (redraw : Redraw hF S H R K L)
    (U V : Place k F → Matrix (Fin d) (Fin d) F) (hu : ∀ p, V p * U p = 1)
    (hfin : {p | vop p (U p) * vop p (V p) ≠ 1}.Finite) (t : F) (ht : Transcendental k t)
    (Dt : Divisor k F) (hDt : 0 ≤ Dt) (hT : ∀ i, (![t,1] : Fin 2 → F) i ∈ riemannRochSpace Dt)
    (T₀ C₀ r : ℕ) (hr : (4*(T₀+1)^2+4*C₀+4)*forkK C B T (genus k F + p₀.degree) R K L < r)
    (hTT : Divisor.degree Dt ≤ T₀) (hH : ∀ a, height hF (S.x a) ≤ H)
    (hΔ : ∀ P : Finset (Place k F), (∑ p ∈ P, p.degree*frameErr U V p) ≤ C₀*(H+1))
    (hhyp : ∀ p, ∀ y : Fin d → F, y ≠ 0 →
      r^2 * (univ.filter fun a : A => p.valuation (y ⬝ᵥ (U p *ᵥ S.x a)) < vht p y * vht p (U p *ᵥ S.x a)).card ≤ Fintype.card A)
    (hgeo : CurveSmall (k₀:=k₀) S.x (2*((T₀+1)*r)) r) : False := by
  obtain ⟨P,h1⟩ := lower hF p₀ S loops ld redraw U V hu hfin
  have h2 := upper si hF hc S.x S.nonzero S.pairs U V hu t ht Dt hDt hT T₀ H C₀ r
    ((Nat.zero_le _).trans_lt hr) hTT hH P (hΔ P) (fun p _ y hy => hhyp p y hy) hgeo
  let M := (H+1)*cap A
  let A₀ := forkK C B T (genus k F + p₀.degree) R K L
  let B₀ := 4*(T₀+1)^2+4*C₀+4
  let Q := ∑ q, ∑ a, ∑ p ∈ P, p.degree * frameCost S.x U q p a
  rw [mul_comm] at h1
  change M ≤ A₀*Q at h1
  rw [mul_assoc] at h2
  change r*Q ≤ B₀*M at h2
  have hp : 0 < M := Nat.mul_pos (Nat.succ_pos H) (pow_pos Fintype.card_pos _)
  exact (not_lt_of_ge (calc r*M ≤ r*(A₀*Q) := Nat.mul_le_mul_left _ h1
      _ = A₀*(r*Q) := by ring
      _ ≤ A₀*(B₀*M) := Nat.mul_le_mul_left _ h2
      _ = B₀*A₀*M := by ring)) (Nat.mul_lt_mul_of_pos_right hr hp)

end
end Erdos101.FFEnd9
