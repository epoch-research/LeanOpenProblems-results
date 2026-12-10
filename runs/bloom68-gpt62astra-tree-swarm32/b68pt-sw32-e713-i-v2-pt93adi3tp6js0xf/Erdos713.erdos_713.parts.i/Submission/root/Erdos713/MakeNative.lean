import Submission.Erdos713.SuppPool
import Submission.Erdos713.HostScales

/-! # Passing from a regular support and its path estimates to the native selection data -/
namespace Erdos713.BoolNet
open E713 SimpleGraph Finset PPath NativeSpec
open scoped BigOperators Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]

structure PathEstimates (F : Pattern) (k t : ℕ) (ι : V ↪ W) (G : SimpleGraph W)
    (D : SimpleGraph V) (q H J : ℕ) (p C c m : ℝ) where
  pin : V → V → Finset W
  near : W → Finset V
  raw : V → V → Trace k V → ℝ
  cert : ∀ x y, D.Adj x y → ∃ e : LinkConfig G q (ι x) (ι y), e.supportList ⊆ pin x y
  pinWidth : ∀ x y, (pin x y).card ≤ 2*q
  nearWidth : ∀ w, (near w).card ≤ J
  dangerWidth : ∀ x, (RoleMate.danger near x).card ≤ J
  light : ∀ x w, x ∉ near w → (commonF G (ι x) w).card ≤ H
  wired : ∀ a b r, 0 < raw a b r → Wired ι G a b r
  gateAdj : ∀ a b r, 0 < raw a b r → ∀ j (side : Bool), D.Adj (locals r (j,.center)) (locals r (j,.wing side))
  nn : ∀ a b r, 0 ≤ raw a b r
  total : ∀ a b, (∑ r, raw a b r) ≤ C / Fintype.card V
  clean : p ≤ 𝔼 a, 𝔼 b, (Fintype.card V:ℝ)*evMass (raw a b) (Good pin near a b)
  hitC : ∀ a b z, evMass (raw a b) (fun r => z ∈ coreSet r) ≤ c / Fintype.card V
  hitM : ∀ a b w, a ∉ near w → b ∉ near w → evMass (raw a b) (fun r => w ∈ markSet pin r) ≤ m / Fintype.card V

lemma package_native (F : Pattern) (k t : ℕ) (ι : V ↪ W) (G : SimpleGraph W) (D : SimpleGraph V)
    (sub : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) {s : ℕ} (free : LinkFree G s)
    {q H J K : ℕ} (hq : q=certLen F k t) {a Δ p C γ δ c m : ℝ}
    (hΔ : 0 < Δ) (hp : 0 ≤ p) (hC : 0 < C) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (dlo : ∀ x, a*Δ ≤ D.degree x) (dhi : ∀ x, (D.degree x:ℝ) ≤ Δ)
    (S : PathEstimates F k t ι G D q H J p C c m)
    (gap : γ + (roles F:ℝ)^2 / Fintype.card V +
      ((F.edgeCount:ℝ)*(roles F:ℝ)*me k q J (Fintype.card V) C + (roles F:ℝ)^2*mm q J (Fintype.card V))/δ < (p/C)^((F.leftSize*F.rightSize)*F.edgeCount))
    (room : ((roles F:ℝ) + F.edgeCount*(u k:ℝ))*c + F.edgeCount*(v k q:ℝ)*m + (roles F:ℝ)*δ < γ*C)
    (res : used F k t q + roles F*J + cores F k + 2*q ≤ K)
    (size : ((roles F*⌊δ*Δ⌋₊ + used F k t q*(1+2*s*(K+1)) + used F k t q*H + cores F k + used F k t q : ℕ):ℝ) < a*Δ) :
    Nonempty (NativeData F k t ι G) := by
  refine ⟨⟨q,s,K,H,J,J,Δ,p,C,γ,δ,c,m,pool D ι,ctlOf ι S.pin,S.pin,S.near,S.raw,free,
    hq.ge,?_,hΔ,hp,hC,hγ,hδ,hc,hm,pool_subset ι sub,?_,?_,pool_certs ι S.cert,S.pinWidth,
    S.nearWidth,S.dangerWidth,S.light,S.wired,?_,S.nn,S.total,S.clean,S.hitC,S.hitM,gap,room,res,?_⟩⟩
  · rw [hq]; exact q_role_room ..
  · simpa only [pool_card] using dhi
  · intro x z _; exact S.pinWidth ..
  · intro a b r h j side; exact S.cert _ _ (S.gateAdj a b r h j side)
  · intro x; rw [pool_card]; exact_mod_cast size.trans_le (dlo x)
end
end Erdos713.BoolNet
