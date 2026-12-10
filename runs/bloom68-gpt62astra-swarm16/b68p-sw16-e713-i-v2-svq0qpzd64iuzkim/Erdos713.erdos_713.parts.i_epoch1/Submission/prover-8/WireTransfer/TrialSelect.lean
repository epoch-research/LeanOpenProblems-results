import Submission.WireTransfer.TrialInputs

/-! # Select a common frame and both projection poles with all seven good raw inputs -/

namespace Erdos713.WT.Plane

open Erdos713.WGeo

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

/-- This predicate does not preselect any wire realizations. Among the six true
secants the input triples use the same actual named point labels; on the seventh
its third point is the genuine meet on the ray to `Z`. -/
def Selected (OK : Input G.I → Prop) (a : G.Trial) : Prop :=
  G.ProjGeneric a.1 a.2.1 a.2.2.1 a.2.2.2 ∧
    Trial.U G a ≠ Trial.Z G a ∧ ¬G.I (Trial.U G a) (Trial.g G a) ∧ G.UZDefined a ∧
      ∃ ht : G.TipDefined a, OK (G.tipInput a ht) ∧ ∀s, OK (G.secInput a s)

private theorem count_cover6 {A : Type*} [Finite A] (t₁ t₂ t₃ t₄ t₅ t₆ : Set A)
    (h : ∀ a, a ∈ t₁ ∨ a ∈ t₂ ∨ a ∈ t₃ ∨ a ∈ t₄ ∨ a ∈ t₅ ∨ a ∈ t₆) :
    Nat.card A ≤ Nat.card t₁ + Nat.card t₂ + Nat.card t₃ + Nat.card t₄ + Nat.card t₅ + Nat.card t₆ := by
  have incl : Set.univ ⊆ t₁ ∪ (t₂ ∪ (t₃ ∪ (t₄ ∪ (t₅ ∪ t₆)))) := fun a _ => h a
  rw [← Set.ncard_univ]
  calc
    _ ≤ _ := Set.ncard_mono incl
    _ ≤ _ := by
      change _ ≤ t₁.ncard + t₂.ncard + t₃.ncard + t₄.ncard + t₅.ncard + t₆.ncard
      have h₁ := Set.ncard_union_le t₁ (t₂ ∪ (t₃ ∪ (t₄ ∪ (t₅ ∪ t₆))))
      have h₂ := Set.ncard_union_le t₂ (t₃ ∪ (t₄ ∪ (t₅ ∪ t₆)))
      have h₃ := Set.ncard_union_le t₃ (t₄ ∪ (t₅ ∪ t₆))
      have h₄ := Set.ncard_union_le t₄ (t₅ ∪ t₆)
      have h₅ := Set.ncard_union_le t₅ t₆
      omega

private theorem root_budget {δ q x : ℝ} (hδ : 0 ≤ δ) (_hq : 0 ≤ q)
    (h : x^2 ≤ (2*δ)*q^28) : x ≤ Real.sqrt (2*δ) * q^14 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (2*δ)*q^28 := h
    _ = (Real.sqrt (2*δ)*q^14)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

/-- Quantitative finite transfer. `OK` is a predicate on freely chosen
`WGeo.Input`s, so it may, for example, be existence of an arbitrary sufficiently
robust macro above that input. All fibres and failures here are measured on the
ordinary, label-separated frame system of `G`. -/
theorem exists_selected_inputs {c δ : ℝ} (hq : 1 ≤ q) (hn : Fintype.card P = q^2)
    (OK : Input G.I → Prop) (hf : c*(q:ℝ)^8 ≤ Nat.card (Frame G.I))
    (hδ : 0 ≤ δ) (hjp : (missingPairs G.I : ℝ) ≤ δ*(q:ℝ)^4)
    (hml : (missingPairs (fun l p => G.I p l) : ℝ) ≤ δ*(q:ℝ)^4)
    (hbad : (Nat.card {i : Input G.I // ¬OK i} : ℝ) ≤ δ*(q:ℝ)^11)
    (hgap : 456/(q:ℝ) + 7*δ + 2*Real.sqrt (2*δ) < c) :
    ∃ a : G.Trial, G.Selected OK a := by
  classical
  let nf := {a : G.Trial | ¬G.ProjGeneric a.1 a.2.1 a.2.2.1 a.2.2.2}
  let dg := {a : G.Trial | G.I (Trial.U G a) (Trial.g G a) ∨ Trial.U G a = Trial.Z G a}
  let uj := {a : G.Trial | ¬ G.UZDefined a}
  let tm := {a : G.Trial | G.UZDefined a ∧ ¬G.TipDefined a}
  let tb := {a : G.Trial | G.UZDefined a ∧ ¬G.I (Trial.U G a) (Trial.g G a) ∧
    ∃ ht : G.TipDefined a, ¬OK (G.tipInput a ht)}
  let sb := {a : G.Trial | ∃ s, ¬OK (G.secInput a s)}
  have hqpos : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  by_contra bad
  have cover := count_cover6 nf dg uj tm tb sb fun a => by
    by_cases hg : G.ProjGeneric a.1 a.2.1 a.2.2.1 a.2.2.2
    case neg => exact .inl hg
    apply Or.inr
    by_cases hdeg : G.I (Trial.U G a) (Trial.g G a) ∨ Trial.U G a = Trial.Z G a
    case pos => exact .inl hdeg
    apply Or.inr
    by_cases hu : G.UZDefined a
    case neg => exact .inl hu
    apply Or.inr
    by_cases ht : G.TipDefined a
    case neg => exact .inl ⟨hu,ht⟩
    apply Or.inr
    by_cases hbt : OK (G.tipInput a ht)
    case neg => exact .inl ⟨hu,fun h => hdeg (.inl h),ht,hbt⟩
    apply Or.inr
    by_contra! h
    exact bad ⟨a,hg,fun hz => hdeg (.inr hz),fun hoff => hdeg (.inl hoff),hu,ht,hbt,
      fun s => by_contra fun hh => h ⟨s,hh⟩⟩
  have cnf : (Nat.card nf : ℝ) ≤ 454*(q:ℝ)^13 := by
    exact_mod_cast G.card_proj_nongeneric_all_le hq hn.le
  have cdg : (Nat.card dg : ℝ) ≤ 2*(q:ℝ)^13 := by
    exact_mod_cast G.card_terminal_degenerate_le hq hn.le
  have cjp : (Nat.card uj : ℝ) ≤ δ*(q:ℝ)^14 := calc
    _ ≤ (missingPairs G.I : ℝ)*(q:ℝ)^10 := by exact_mod_cast G.card_uz_undefined_le hn.le
    _ ≤ _ := (mul_le_mul_of_nonneg_right hjp (by positivity : 0 ≤ (q:ℝ)^10)).trans_eq (by ring)
  have cml : (Nat.card tm : ℝ) ≤ Real.sqrt (2*δ)*(q:ℝ)^14 := by
    apply root_budget hδ hqpos.le
    calc
      _ ≤ (missingPairs (fun l p => G.I p l) : ℝ)*(q:ℝ)^7*(2*(q:ℝ)^17) := by
        exact_mod_cast G.card_tip_undefined_sq_le hn.le
      _ ≤ δ*(q:ℝ)^4*(q:ℝ)^7*(2*(q:ℝ)^17) := by gcongr
      _ = _ := by ring
  have ctb : (Nat.card tb : ℝ) ≤ Real.sqrt (2*δ)*(q:ℝ)^14 := by
    apply root_budget hδ hqpos.le
    calc
      _ ≤ (Nat.card {i : Input G.I // ¬OK i} : ℝ)*(2*(q:ℝ)^17) := by
        exact_mod_cast G.card_tipInput_fail_sq_le hn.le OK
      _ ≤ δ*(q:ℝ)^11*(2*(q:ℝ)^17) := by gcongr
      _ = _ := by ring
  have csb : (Nat.card sb : ℝ) ≤ 6*(δ*(q:ℝ)^14) := calc
    _ ≤ 6*((Nat.card {i : Input G.I // ¬OK i} : ℝ)*(q:ℝ)^3) := by
      exact_mod_cast G.card_any_secInput_fail_le OK
    _ ≤ 6*((δ*(q:ℝ)^11)*(q:ℝ)^3) := by gcongr
    _ = _ := by ring
  have total : Nat.card G.Trial = Nat.card (Frame G.I) * q^6 := by
    simp only [Trial, Nat.card_prod, Nat.card_eq_fintype_card (α := P), hn]
    ring
  rw [total] at cover
  have ccover : (Nat.card (Frame G.I) : ℝ) * (q:ℝ)^6 ≤ Nat.card nf + (Nat.card dg : ℝ) +
      Nat.card uj + Nat.card tm + Nat.card tb + Nat.card sb := by exact_mod_cast cover
  have lhs : c*(q:ℝ)^14 ≤ (Nat.card (Frame G.I) : ℝ)*(q:ℝ)^6 :=
    (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (q:ℝ)^6)).trans' (le_of_eq (by ring))
  have hlt := mul_lt_mul_of_pos_right hgap (by positivity : (0:ℝ) < (q:ℝ)^14)
  have norm : (456/(q:ℝ) + 7*δ + 2*Real.sqrt (2*δ))*(q:ℝ)^14 =
      456*(q:ℝ)^13 + 7*(δ*(q:ℝ)^14) + 2*(Real.sqrt (2*δ)*(q:ℝ)^14) := by
    field_simp
  rw [norm] at hlt
  linarith only [lhs, ccover, cnf, cdg, cjp, cml, ctb, csb, hlt]

/-- Uniform tolerance and threshold, independent of the incidence structure and
input predicate, for any fixed positive frame abundance `c`. -/
theorem tolerances {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q → 1 ≤ q ∧
      456/(q:ℝ) + 7*δ + 2*Real.sqrt (2*δ) < c := by
  let δ := min (c/28) (c^2/128)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hfirst : 7*δ ≤ c/4 := by linarith [min_le_left (c/28) (c^2/128)]
  have hroot : Real.sqrt (2*δ) ≤ c/8 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    dsimp [δ]; nlinarith [min_le_right (c/28) (c^2/128)]⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (912/c)
  refine ⟨δ,hd,N+1,fun q hq => ⟨by omega,?_⟩⟩
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have leq : (N:ℝ) ≤ q := by exact_mod_cast (by omega : N ≤ q)
  have h := (div_lt_iff₀ hc).mp (hN.trans_le leq)
  have part : 456 / (q:ℝ) < c/2 := (div_lt_iff₀ hq').mpr (by nlinarith)
  linarith

end Erdos713.WT.Plane
