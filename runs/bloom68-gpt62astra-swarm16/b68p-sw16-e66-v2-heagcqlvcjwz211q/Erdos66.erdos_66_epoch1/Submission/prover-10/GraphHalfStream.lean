import Submission.GraphHalf
import Submission.StreamMultiplicity

/-! # Half-row graph bounds for the physical ambiguity mark -/

namespace Erdos66.Stream.GraphHalf
open Finset ProductBernoulli Multiplicity

lemma ambiguous_swap_of_ambiguous {S : Finset ℕ} {c : ℕ→ℕ} {a : ℕ×ℕ} : Ambiguous S c a → Ambiguous S c a.swap := by
  rintro ⟨b,hb,hne⟩
  rcases mem_filter.mp hb with ⟨h,hc,h1,h2⟩
  have hh := mem_product.mp h
  refine ⟨b.swap,mem_filter.mpr ⟨mem_product.mpr ⟨hh.2,hh.1⟩,?_,h2,h1⟩,fun e => hne (Prod.swap_injective e)⟩
  dsimp; omega

/-- Exactly `MaskedHalf.mark C (fun r => Ambiguous (C.S r) (C.color r))`. -/
def collision (C : Configuration) (ij z : ℕ×ℕ) : Prop :=
  ∃ r ∈ shared C ij.1 ij.2, Ambiguous (C.S r) (C.color r) (digs C r z)

lemma collision_swap (C : Configuration) (ij z : ℕ×ℕ) : collision C ij.swap z.swap ↔ collision C ij z := by
  have h (u v : ℕ×ℕ) : collision C u v → collision C u.swap v.swap := by
    rintro ⟨r,hr,hb⟩
    refine ⟨r,mem_inter.mpr (mem_inter.mp hr).symm,ambiguous_swap_of_ambiguous hb⟩
  exact ⟨fun hx => by simpa using h ij.swap z.swap hx,h ij z⟩

/-- Numeric comparison with the certificate's expectation, rarity and stage
lower-mass hypotheses. `τ` may absorb other error terms in the construction. -/
theorem budget_moments {L H M W loops μ X a b c τ : ℝ} (hL : 0<L) (hW : 0≤W) (hM₀ : 0≤M)
    (hX : X ≤ 2*M) (hμ : 2*μ ∈ Set.Icc (2*H-1-loops-4*M) (2*H))
    (hH : |H/L-1/2| ≤ a) (hM : Real.exp W*(M/L) ≤ b) (hloops : (1+loops)/L ≤ c)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hτ : 2*a+16*b+c ≤ τ) (hτ₁ : τ ≤ 1/2) :
    L/4 ≤ μ ∧ ((1-τ)*L ≤ 2*μ ∧ 2*μ ≤ (1+τ)*L) ∧ Real.exp W*X ≤ τ*μ/2 := by
  have hm : Real.exp W*M ≤ b*L := by rw [←mul_div_assoc] at hM; exact (div_le_iff₀ hL).mp hM
  have hm' : M ≤ b*L := calc
    M ≤ Real.exp W*M := le_mul_of_one_le_left hM₀ (Real.one_le_exp hW)
    _ ≤ _ := hm
  have hl := (div_le_iff₀ hL).mp hloops
  have ⟨a1,a2⟩ := abs_le.mp hH
  have al := (le_div_iff₀ hL).mp (show 1/2-a≤H/L by linarith)
  have au := (div_le_iff₀ hL).mp (show H/L≤1/2+a by linarith)
  have hτ' := mul_le_mul_of_nonneg_right hτ hL.le
  have h1 (x : ℝ) (hx : 0≤x) := mul_nonneg hx hL.le
  have hc' := h1 c hc
  have hb' := h1 b hb
  have hcal : (1-τ)*L ≤ 2*μ ∧ 2*μ ≤ (1+τ)*L := by
    constructor <;> nlinarith [hμ.1,hμ.2]
  have hμ' : L/4 ≤ μ := by nlinarith [hcal.1,h1 _ (show 0≤1/2-τ by linarith)]
  refine ⟨hμ',hcal,?_⟩
  have he := mul_le_mul_of_nonneg_left hX (Real.exp_nonneg W)
  have hr := mul_le_mul_of_nonneg_left hμ' hb
  have ht2 : 16*b≤τ := by linarith
  have hu := mul_le_mul_of_nonneg_right ht2 (show 0≤μ by linarith)
  linarith [show Real.exp W*(2*M)=2*(Real.exp W*M) by ring]


/-- Pointwise connection to the graph certificate on a sorted finite near list.
The only combinatorial input is that a non-unique key pair has a collision. -/
theorem certify_moments (C : Configuration) (idx : ℕ → ℕ) (p : Key → ℝ) (hp : Legal p) (hj : C.ValidIndex idx)
    (hm : Monotone (place C.B)) (n : ℕ) (T : Finset (ℕ×ℕ)) (hT : ∀ u∈T, u.1≤u.2)
    (hd : ∀ i l, symmList T (i,l) → ∀ x ∈ C.rawPairs i l n, ∀ y ∈ C.rawPairs i l n,
      x ≠ y → C.pairKey i l x = C.pairKey i l y → collision C (i,l) x)
    {L W a b c τ : ℝ} (hL : 0<L) (hW : 0≤W)
    (hH : |(∑ ij∈T,pairMass C p n ij)/L - 1/2| ≤ a)
    (hM : Real.exp W * ((∑ ij∈T,subMass C p (collision C) n ij)/L) ≤ b)
    (hloop : (1+((C.loopPairs idx (symmList T) n).card:ℝ))/L ≤ c)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hτ : 2*a+16*b+c ≤ τ) (hτ' : τ ≤ 1/2) :
    let E := C.graphKeys idx (symmList T) n
    let μ := ∑ e∈E, coeff p e
    L/4 ≤ μ ∧ ((1-τ)*L ≤ 2*μ ∧ 2*μ ≤ (1+τ)*L) ∧
      Real.exp W * (∑ e∈E, C.extra idx (symmList T) n e * coeff p e) ≤ τ*μ/2 := by
  have hh := graph_moments C n T p hp hj (symmList_swap T) (represents_symmList C hm idx n T hT)
    (collision C) (collision_swap C) hd
  have hn₀ : (0:ℝ) ≤ ∑ ij∈T,subMass C p (collision C) n ij :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => mul_nonneg (hp _).1 (hp _).1))
  exact budget_moments hL hW hn₀ hh.1 hh.2 hH hM hloop ha hb hc hτ hτ'

end Erdos66.Stream.GraphHalf
