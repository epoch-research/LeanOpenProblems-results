import Submission.Erdos713.Frozen
import Submission.Erdos713.MakeNative

/-! # Compatibility of the scalar margin choices with the path and book budgets -/
namespace Erdos713.BoolNet
open E713 NativeSpec PPath Filter
open scoped Classical
noncomputable section

def limJ (s : ℕ) (θ : ℝ) := 1+⌈(s:ℝ)/θ⌉₊
def limH (θ Δ : ℝ) := ⌈θ*Δ⌉₊
def coreError (k K : ℕ) (C Δ : ℝ) := (k:ℝ)*C*((1+3*(K:ℝ))*(1/Δ)+(1/Δ))
def markError (k K h J : ℕ) (C Δ : ℝ) := (k:ℝ)*C*2*K*(max ((h:ℝ)/Δ) (((h:ℝ)+J)/Δ) + (((h:ℝ)+J)/Δ))
abbrev frozenBudget (F : Pattern) (k t s K : ℕ) (a p C γ δ θ n Δ : ℝ) :=
  let q := certLen F k t
  Scale.Frozen (roles F) F.edgeCount k q K (roles F + F.edgeCount*(u k)) (F.edgeCount*(v k q))
    (used F k t q) (cores F k) s ((F.leftSize*F.rightSize)*F.edgeCount) a p C γ δ θ n Δ

lemma make_frozen (F : Pattern) (k t s K : ℕ) (a p C : ℝ) (ha : 0 < a) (hp : 0 < p) (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ A : ℝ, 1 ≤ A ∧
      ∀ n Δ : ℝ, A ≤ n → A ≤ Δ → frozenBudget F k t s K a p C γ δ θ n Δ :=
  Scale.frozen _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hp hC

lemma combine_frozen {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (F : Pattern) (k t s K : ℕ) (ι : V ↪ W) (G : SimpleGraph W) (D : SimpleGraph V)
    (sub : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) (free : LinkFree G s) {a Δ p C γ δ θ : ℝ}
    (hd : 0 < Δ) (hp : 0 < p) (hC : 0 < C) (hγ : 0 < γ) (hδ : 0 < δ)
    (dlo : ∀ x, a*Δ ≤ D.degree x) (dhi : ∀ x, (D.degree x:ℝ) ≤ Δ)
    (num : frozenBudget F k t s K a p C γ δ θ (Fintype.card V) Δ)
    (S : PathEstimates F k t ι G D (certLen F k t) (limH θ Δ) (limJ s θ) p C (coreError k K C Δ)
      (markError k K (limH θ Δ) (limJ s θ) C Δ)) : Nonempty (NativeData F k t ι G) := by
  let q := certLen F k t
  let Z := used F k t q
  let J := limJ s θ
  let h := limH θ Δ
  let Kr := Z + roles F*J + cores F k + 2*q
  have hc : 0 ≤ coreError k K C Δ := by unfold coreError; positivity
  have hm : 0 ≤ markError k K h J C Δ := by unfold markError; positivity
  refine package_native F k t ι G D sub free rfl hd hp.le hC hγ.le hδ hc hm dlo dhi S ?_ ?_ (K:=Kr) le_rfl ?_
  · convert num.gap using 1
    simp only [me,mm,NativeSpec.v,limJ,J,q,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · convert num.marks using 1
    simp only [NativeSpec.u,NativeSpec.v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,coreError,markError,limH,limJ,J,h]
    ring
  · simpa only [Z,Kr,J,h,limH,limJ,q,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using num.room
end
end Erdos713.BoolNet
