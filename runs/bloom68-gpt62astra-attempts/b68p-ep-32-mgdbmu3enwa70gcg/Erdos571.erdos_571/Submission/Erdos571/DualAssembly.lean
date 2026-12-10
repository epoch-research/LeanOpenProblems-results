import Submission.Erdos571.DualTilePower
import Submission.Erdos571.DualTileBase
import Submission.Erdos571.DualTileUpper
import Submission.Erdos571.CleanLower

/-! Conditional single-graph conclusion. The only hypothesis is the marked
frame transfer: the star base, private-only recursion, unmarked upper bound,
matching lower bound and rational arithmetic are all internal. -/
namespace E571Work.Dual
open E571Work.Tile SimpleGraph Filter Asymptotics

private lemma exists_density_params(α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ a c : ℕ, 0 < a ∧ α = 2 - (a:ℚ)/(a+c) := by
  let d : ℚ := 1/(2-α) - 1
  have hpos : 0 < 2 - α := sub_pos.mpr hα'
  have hd : 0 ≤ d := sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by linarith))
  have hr : (d.num.toNat : ℚ) / d.den = d := by
    convert d.num_div_den using 2
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd)
  refine ⟨d.den,d.num.toNat,d.pos,?_⟩
  have hn : 0 < (d.den : ℚ) := by exact_mod_cast d.pos
  have hv : 0 < (d.den:ℚ) + d.num.toNat := by positivity
  rw [div_eq_iff hn.ne'] at hr
  have alg (u v : ℚ) (huv : u = (1/(2-α) - 1)*v) (hne : v+u ≠ 0) : α = 2-v/(v+u) := by
    field_simp [hpos.ne'] at huv
    field_simp [hne]
    linarith
  exact alg _ _ hr hv.ne'

/-- `s` counts interior vertices, not edges, on the replacement paths. -/
def TransferHyp : Prop := ∀ {U E : Type} [Fintype U] [Fintype E] [Nonempty E]
  (F : Frame U E) {δ : ℝ}, 0 ≤ δ → δ < 1 → Robust F δ →
    ∀ s : ℕ, Robust (dual F s) (1 / ((s:ℝ)+2-δ))

noncomputable def excess (a c : ℕ) : ℝ := c / ((a:ℝ)+c)

/-- A single positive tile with the right counts and a marked upper bound
for *every* positive power (with a power-dependent constant). -/
def AtExcess (δ : ℝ) : Prop := ∃ a c r : ℕ, ∃ P : Tile a c r, 0 < a ∧
  δ = excess a c ∧ ∀ t : ℕ, 0 < t → Robust (P.powerFrame t) δ

private lemma exponent_eq {a c : ℕ} (ha : 0 < a) :
    1 + excess a c = 2 - (a:ℝ)/((a:ℝ)+c) := by
  have h : (a:ℝ)+c ≠ 0 := by positivity
  unfold excess; field_simp; ring

private lemma excess_step {a c : ℕ} (ha : 0 < a) (s : ℕ) :
    excess (Split.A a c s) (a+c) = 1 / ((s:ℝ)+2-excess a c) := by
  simp only [excess,Split.A,Nat.cast_add,Nat.cast_mul]
  have h : (a:ℝ)+c ≠ 0 := by positivity
  have he : (s:ℝ)+2-c/((a:ℝ)+c) = ((a+s*((a:ℝ)+c))+(a+c)) / (a+c) := by
    field_simp; ring
  rw [he,one_div_div]

lemma atExcess_zero : AtExcess 0 :=
  ⟨1,0,1,starTile,by decide,by norm_num [excess],fun t _ ↦ starTile_robust t⟩

lemma AtExcess.step (transfer : TransferHyp) {δ : ℝ} (hδ : AtExcess δ) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (s : ℕ) : AtExcess (1 / ((s:ℝ)+2-δ)) := by
  obtain ⟨a,c,r,P,ha,rfl,hP⟩ := hδ
  refine ⟨_,_,_,P.dualTile s,by unfold Split.A; omega,(excess_step ha s).symm,?_⟩
  intro t ht
  have : Nonempty (Fin t × Fin (a+c)) := ⟨⟨⟨0,ht⟩,⟨0,by omega⟩⟩⟩
  exact P.dualTile_robust s t (transfer _ h0 h1 (hP t ht) s)

/-- Write the predecessor with denominator `p`, strictly smaller than `q`.
No reduction to lowest terms is needed, even when the predecessor is zero. -/
private lemma descent {p q : ℕ} (hp : 0 < p) (hpq : p < q) : ∃ s u : ℕ, u < p ∧
    (p:ℝ)/q = 1 / ((s:ℝ)+2-(u:ℝ)/p) := by
  let k := (q-1)/p
  let u := p-1-(q-1)%p
  have hk : 0 < k := Nat.div_pos (by omega) hp
  have hr := Nat.mod_lt (q-1) hp
  have hv : (q-1)%p + p*k = q-1 := Nat.mod_add_div ..
  have hu : u < p := by dsimp [u]; omega
  let s := k-1
  have h : (s+2)*p = q+u := by
    rw [show s+2 = k+1 by dsimp [s]; omega,Nat.add_mul,Nat.one_mul,Nat.mul_comm k p]
    dsimp [u]; omega
  have h' : ((s:ℝ)+2)*p = (q:ℝ)+u := by exact_mod_cast h
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have he : (s:ℝ)+2-(u:ℝ)/p = (q:ℝ)/p := by field_simp; linarith
  exact ⟨s,u,hu,by rw [he,one_div_div]⟩

theorem atExcess_fraction (transfer : TransferHyp) (p q : ℕ) (hlt : p < q) : AtExcess ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp : p = 0
    · simpa [hp] using atExcess_zero
    obtain ⟨s,u,hu,he⟩ := descent (Nat.pos_of_ne_zero hp) hlt
    rw [he]; apply (ih p hlt u hu).step transfer (by positivity) _ s
    exact (div_lt_one (by positivity : (0:ℝ) < p)).mpr (by exact_mod_cast hu)

/-- The full positive statement of Erdős 571 from the explicit transfer.
The ordinary upper and lower estimates are for the very same tile power. -/
theorem erdos_571_of_transfer (transfer : TransferHyp) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(α:ℝ)) := by
  intro α h₁ h₂
  obtain ⟨a,c,ha,hα⟩ := exists_density_params α h₁ h₂
  have target : (α:ℝ) = 1 + excess a c := by rw [exponent_eq ha,hα]; push_cast; rfl
  have h : AtExcess (excess a c) := by
    simpa only [excess,Nat.cast_add] using atExcess_fraction transfer c (a+c) (by omega)
  obtain ⟨A,C,R,P,hA,hδ,hP⟩ := h
  obtain ⟨t,ht,lower⟩ := P.clean_lower hA
  let e := Fintype.equivFin (Slots t A R)
  refine ⟨_,(P.power t).map e,(colorable_congr (Iso.map e _)).mp (P.power_bipartite t),?_⟩
  simp only [← extremalNumber_congr_right (Iso.map e _),target]
  refine ⟨P.upper_of_robust (hP t ht),?_⟩
  rw [hδ,exponent_eq hA]; exact lower t le_rfl

end E571Work.Dual
