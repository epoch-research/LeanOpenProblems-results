import Submission.PlaceLayers
import Submission.ApproximateGauge

/-!
# Actual bounded-height gauges from mixed-place and scalar-contact sparsity

On dense marked split-unit diagrams in a one-variable function field over an algebraically
closed constant field, two uniform geometric quotas suffice to extract genuine short gauges
with normalized residual heights as small as desired. All divisor discrepancies are global.
-/
noncomputable section
namespace Erdos104.GaugeLayer

open TauCeti TauCeti.AlgebraicGeometry Finset Erdos104.FunctionHeight Erdos104.ApproximateGauge
attribute [local instance] Classical.propDecidable Classical.decEq
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma mass_eq_nat {P : Type*} (v : P →₀ ℤ) : mass v = (Diagram.dmass v : ℝ) := by
  simp only [Diagram.dmass,Finsupp.sum,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs,mass]

/-- In this setting, the `poleMass` used by short-gauge extraction counts the ordinary
function-field height, since all normalized places have residue degree one. -/
lemma poleMass_eq_height [IsAlgClosed k] (hF : IsFunctionField k F) (x : Fˣ) :
    poleMass (Divisor.principal hF x) = (height hF (x:F) : ℝ) := by
  let D := Divisor.principal hF x
  let N := poleDiv hF (x:F)
  have hc (v : Place k F) : N v = max (-(D v)) 0 := by
    change N.coeff v = max (-D.coeff v) 0
    simp [N,D]
  have hs : N.support ⊆ D.support := by
    intro v hv; by_contra hn
    have hh := Finsupp.notMem_support_iff.mp hn
    exact Finsupp.mem_support_iff.mp hv (by simp [hc,hh])
  change poleMass D = (Divisor.degree N : ℝ)
  rw [Divisor.degree_apply_of_isAlgClosed hF]
  have hext : ∑ v ∈ N.support, N v = ∑ v ∈ D.support, N v :=
    sum_subset hs (fun _ _ h => Finsupp.notMem_support_iff.mp h)
  rw [hext,Int.cast_sum,poleMass]
  exact sum_congr rfl fun v _ => by rw [hc, Int.cast_max, Int.cast_neg, Int.cast_zero, max_comm]

namespace Diagram
variable {I E : Type*} (D : Diagram F I E) (hF : IsFunctionField k F)

private lemma chord_product (e : E) (a c : Fin 3) (hc : a ≠ c) :
    D.u e a * D.u e c = -(D.z (D.site e a)-D.z (D.site e c)) / (D.w (D.site e a)-D.w (D.site e c)) := by
  apply (eq_div_iff (sub_ne_zero.mpr (fun h => hc (D.site_inj _ (D.w_inj h))))).mpr
  unfold u
  linear_combination (D.z (D.site e c)-D.Z e) * (D.inc e a) -
    (D.z (D.site e a)-D.Z e) * (D.inc e c)

/-- Individual observed gains have bounded height without any hypothesis on the centers.
Use both chord slopes to the third site at the mark. -/
theorem height_gain {H : ℕ} (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H)
    (e : E) (a b : Fin 3) : height hF (D.gain e a b : F) ≤ 8*(H:ℤ) := by
  by_cases hh : a = b
  · subst b; simp [gain]
  obtain ⟨c,ha,hb⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
    fin_cases a <;> fin_cases b <;> decide
  have hp (j : Fin 3) (hj : j ≠ c) : height hF (D.u e j*D.u e c) ≤ 4*(H:ℤ) := by
    rw [D.chord_product _ _ _ hj]
    apply (height_div hF _ _).trans
    rw [height_neg]
    have h₁ := height_sub hF (D.z (D.site e j)) (D.z (D.site e c))
    have h₂ := height_sub hF (D.w (D.site e j)) (D.w (D.site e c))
    linarith [hz (D.site e j), hz (D.site e c), hw (D.site e j), hw (D.site e c)]
  simp only [gain,unitSpoke,Units.val_div_eq_div_val,Units.val_mk0]
  rw [show D.u e a / D.u e b = (D.u e a*D.u e c)/(D.u e b*D.u e c) by
    rw [mul_div_mul_right _ _ (D.u_ne _ _)]]
  exact (height_div hF _ _).trans (by linarith [hp a ha,hp b hb])

/-- Short-gauge error needs a multiple of the inverse density and desired height precision. -/
def precisionIndex (L m : ℕ) := 10*L*(m+1)

/-- A mixed-envelope cutoff suitable for precision `m` at inverse density `L`. -/
def EnvelopeCut (Q : ℕ → ℕ) (K L m s : ℕ) : Prop :=
  let r := precisionIndex L m
  ∃ A : ℕ, 0 < A ∧ 2*r*(56+120*K) ≤ A ∧ ∀ i, s < i → (A+1)^2*(A*Q i) ≤ i^2

theorem exists_envelopeCut {Q : ℕ → ℕ} (K L m : ℕ)
    (hsmall : ∀ d, ∃ s, ∀ i, s < i → d*Q i ≤ i^2) : ∃ s, EnvelopeCut Q K L m s := by
  obtain ⟨A,s,ha,hr,hs⟩ := precision_cutoffs (precisionIndex L m) K hsmall
  exact ⟨s,A,ha,hr,hs⟩

variable [Fintype I] [Fintype E]

/-- Dense labeled subsubfamily with short site gains, and **every** one of the nine
corrected gains has height ≤`H/(m+1)`. Only site heights, not individual centers, poles or
seed heights, need be bounded; one may prescribe a dense family `J` of candidate marks. -/
theorem short_gauges [IsAlgClosed k] [Nonempty I] (J : Finset E) {L m K H s : ℕ}
    {Q : ℕ → ℕ} (hs : EnvelopeCut Q K L m s) (hq : Monotone Q) (hQ : D.HereditaryMixed (D.orders hF) Q)
    (hn : s < Fintype.card I) (hc : D.PairCap K) (hz : ∀ i, height hF (D.z i) ≤ H)
    (hw : ∀ i, height hF (D.w i) ≤ H) (hH : 0 < H) (hden : (Fintype.card I)^2 ≤ L*J.card)
    (ht : 4*precisionIndex L m*D.contacts hF s s ≤ (Fintype.card I)^2*H) :
    ∃ B ⊆ J, J.card^2 ≤ 4*K*(Fintype.card I)^2*B.card ∧
      ∃ γ : I → Fˣ, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ t : Fin 3,
        γ i = D.gain e t 1 * D.gain f 1 0) ∧
      (∀ i, height hF (γ i : F) ≤ 16*(H:ℤ)) ∧ ∀ e ∈ B, ∀ a b : Fin 3,
        (m+1:ℕ) * height hF (((D.gain e a b) / (γ (D.site e a)/γ (D.site e b))) : F) ≤ H := by
  obtain ⟨A,ha,hr,hS⟩ := hs
  let n := Fintype.card I
  let M := n/A^2
  let r := precisionIndex L m
  have hsum := D.scaled_cost hF hq hQ r A s ha hr hn hc hz hw hS ht
  let cost (e:E) := D.worstCost hF M e
  change r*(∑ e, cost e) ≤ n^2*H at hsum
  have hJcost : (∑ e ∈ J, cost e) ≤ ∑ e, cost e := sum_le_sum_of_subset (subset_univ _)
  have hnpos : 0 < n := Fintype.card_pos
  have hL : 0 < L := by
    by_contra! h
    have hh : L = 0 := by omega
    simpa [hh] using hden
  let ρ := (H:ℝ) / (5*(m+1 : ℕ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hh' : 10*L*(m+1)*(∑ e ∈ J, cost e) ≤ L*(J.card*H) :=
    ((Nat.mul_le_mul_left r hJcost).trans hsum).trans (by simpa [mul_assoc] using Nat.mul_le_mul_right H hden)
  have hh'' : L*(2*(∑ e ∈ J, cost e)*(5*(m+1))) ≤ L*(J.card*H) := by
    convert hh' using 1 <;> ring
  have hhreal : 2*(∑ e ∈ J, (cost e:ℝ))*(5*((m:ℝ)+1)) ≤ J.card*(H:ℝ) := by
    exact_mod_cast Nat.le_of_mul_le_mul_left hh'' hL
  have htot : 2*(∑ e ∈ J, (cost e:ℝ)) ≤ ρ*J.card := by
    dsimp [ρ]; push_cast
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    simpa [mul_comm] using hhreal
  have hcap (a b : I) : (J.filter (fun e => D.site e 1 = b ∧ D.site e 0 = a)).card ≤ K := by
    apply (card_le_card (filter_subset_filter _ (subset_univ J))).trans
    have h := hc 1 0 (by decide) b a
    rw [card_filter]
    apply le_trans _ h; apply le_of_eq; apply sum_congr rfl; intro e _
    by_cases he : D.site e 1 = b ∧ D.site e 0 = a <;> simp [χ,he]
  have hdom (e : E) (_ : e ∈ J) (a b : Fin 3) : mass (D.deltaDiv hF M e a b) ≤ (cost e:ℝ) := by
    rw [mass_eq_nat]; exact_mod_cast D.pair_le_worst hF M e a b
  obtain ⟨B,hBJ,hB,γ,hγ,hγgain⟩ := divisor_gauges D.site D.unitSpoke J K (Divisor.principal hF)
    (Divisor.principal_mul hF) (D.siteDiv hF M) (fun e => (cost e:ℝ)) hρ hcap htot hdom
  refine ⟨B,hBJ,hB,γ,hγ,?_,?_⟩
  · intro i; rcases hγ i with h | ⟨e,he,f,hf,t,h⟩
    · simp [h]
    · rw [h,Units.val_mul]
      apply (height_mul hF _ _).trans
      have h₁ := D.height_gain hF hz hw e t 1
      have h₂ := D.height_gain hF hz hw f 1 0
      change height hF (D.gain e t 1:F) + height hF (D.gain f 1 0:F) ≤ _
      linarith
  · intro e he a b
    let x := (D.gain e a b) / (γ (D.site e a)/γ (D.site e b))
    have h := hγgain e he a b
    change poleMass (Divisor.principal hF x) ≤ 5*ρ at h
    rw [poleMass_eq_height] at h
    dsimp [ρ] at h; push_cast at h
    rw [←mul_div_assoc, le_div_iff₀ (by positivity)] at h
    have hh : (↑(m+1):ℤ) * height hF (x:F) ≤ ↑H := by
      exact_mod_cast (show ((m:ℝ)+1)*(height hF (x:F):ℝ) ≤ (H:ℝ) by linarith)
    simpa only [x,Units.val_div_eq_div_val] using hh

end Diagram
end Erdos104.GaugeLayer
