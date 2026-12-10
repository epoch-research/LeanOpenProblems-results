import Submission.Proof.BoundaryCriterionDepFanoWeakPairPaddingCharges

/-! Reconcile the finite charges with R18's actual `holeDeficit`, including its
natural-number subtractions. No hypothesized chart or count is substituted. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction LatinRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256
set_option maxHeartbeats 0

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def missingAt (F : Frame G) : ℕ :=
  Fintype.card {q : F.Row × F.Col // ¬ ∃ s p, F.Cell q.1.val q.2.val s p}

lemma defined_real_card (F : Frame G) :
    Fintype.card {q : F.Row × F.Col // ∃ s p, F.Cell q.1.val q.2.val s p} = F.definedCells := by
  let A := {q : F.Row × F.Col // ∃ s p, F.Cell q.1.val q.2.val s p}
  let B := {q : V × V // ∃ s p, F.Cell q.1 q.2 s p}
  let f : A → B := fun q => ⟨(q.val.1.val,q.val.2.val),q.property⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun z : B => z.val.1) h))
      (Subtype.ext (congrArg (fun z : B => z.val.2) h))
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨s,p,hp⟩ := b.property
    exact ⟨⟨(⟨b.val.1,hp.row⟩,⟨b.val.2,hp.col⟩),s,p,hp⟩,rfl⟩
  unfold Frame.definedCells count
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

lemma defined_add_missing (F : Frame G) :
    F.definedCells + missingAt G F = Fintype.card F.Row*Fintype.card F.Col := by
  rw [← defined_real_card G F,missingAt,Fintype.card_subtype_compl]
  have h := Fintype.card_subtype_le (fun q : F.Row × F.Col => ∃ s p, F.Cell q.1.val q.2.val s p)
  rw [Fintype.card_prod] at h ⊢
  omega

lemma missingAt_sum : (∑ F : Frame G, missingAt G F) = Fintype.card {x : Grid G // x.Missing} := by
  let A := Σ F : Frame G, {q : F.Row × F.Col // ¬ ∃ s p, F.Cell q.1.val q.2.val s p}
  let e : A ≃ {x : Grid G // x.Missing} :=
    { toFun := fun a => ⟨⟨a.1,a.2.val⟩,a.2.property⟩
      invFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  simpa only [A,Fintype.card_sigma,missingAt] using h

/-- Exact split into padding and undefined real cells, under the actual pencil
size bound inherited from degree. -/
theorem holeDeficit_split {m : ℕ} (hd : ∀ v, G.degree v ≤ m) :
    holeDeficit G m = (∑ F : Frame G, (m^2-Fintype.card F.Row*Fintype.card F.Col)) +
      Fintype.card {x : Grid G // x.Missing} := by
  rw [← missingAt_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  have h := defined_add_missing G F
  have hrc : Fintype.card F.Row*Fintype.card F.Col ≤ m^2 := by
    simpa only [pow_two] using Nat.mul_le_mul
      ((F.pencil_card_le_degree F.u).trans (hd F.u))
      ((F.pencil_card_le_degree F.v).trans (hd F.v))
  omega

/-- The complete finite six-charge inequality for R18's actual total holes.
The point and line shores have the same U, M and Z because both are copies of
the original ordinary vertex set. -/
theorem holeDeficit_bound_nat {D m : ℕ} (hd : ∀ v, G.degree v ≤ D) (hDm : D ≤ m) :
    holeDeficit G m ≤
      2*m*D^3*(∑ v : V, (m+1-G.degree v)) + 2*m*D^2*Z G +
      2*(U G+M G)*D^3 + 3*Z G*D^3 + 2*Fintype.card V*D*Z G := by
  rw [holeDeficit_split G (fun v => (hd v).trans hDm)]
  have h₁ := padding_bound G hd hDm
  have h₂ := real_holes_bound G hd
  omega

lemma degree_deficit_cast {m : ℕ} (hd : ∀ v, G.degree v ≤ m) :
    ((∑ v : V, (m+1-G.degree v) : ℕ) : ℝ) =
      (Fintype.card V : ℝ)*((m : ℝ)+1) - ∑ v : V, (G.degree v : ℝ) := by
  rw [Nat.cast_sum]
  have hc (v : V) : ((m+1-G.degree v : ℕ) : ℝ) = (m : ℝ)+1-(G.degree v : ℝ) := by
    rw [Nat.cast_sub (show G.degree v ≤ m+1 by have := hd v; omega),Nat.cast_add,Nat.cast_one]
  simp_rw [hc]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- The degree-deficit contribution at the literal ceiling order after isolation. -/
lemma trimmed_degree_deficit (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    ((∑ v : V, (p.order+1-(trimmed G p).degree v) : ℕ) : ℝ) ≤ 5*p.τ*p.q^3 := by
  rw [degree_deficit_cast (trimmed G p) (trimmed_degree_order G p),← p.q_sq]
  have ha := (trimmed_bounds G p he hXi).1
  have hm := mul_le_mul_of_nonneg_left p.padding_gap (sq_nonneg p.q)
  nlinarith

/-- The audited bound 26 τ q^7 for the *actual* total hole deficit, from the
original graph's edge density and raw Xi alone. -/
theorem trimmed_holeDeficit (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    (holeDeficit (trimmed G p) p.order : ℝ) ≤ 26*p.τ*p.q^7 := by
  let J := trimmed G p
  let m : ℝ := p.order
  let s : ℝ := ((∑ v : V, (p.order+1-J.degree v) : ℕ) : ℝ)
  have hm : m ≤ (11/10)*p.q := p.order_le_eleven_tenths
  have hs : s ≤ 5*p.τ*p.q^3 := trimmed_degree_deficit G p he hXi
  obtain ⟨_,hu,_,hM,hZ⟩ := trimmed_bounds G p he hXi
  have h : (holeDeficit J p.order : ℝ) ≤
      2*m*m^3*s + 2*m*m^2*(Z J : ℝ) + 2*((U J : ℝ)+(M J : ℝ))*m^3 +
        3*(Z J : ℝ)*m^3 + 2*p.q^2*m*(Z J : ℝ) := by
    have hn := holeDeficit_bound_nat J (trimmed_degree_order G p) (le_refl p.order)
    have hn' : (holeDeficit J p.order : ℝ) ≤
        2*m*m^3*s + 2*m*m^2*(Z J : ℝ) + 2*((U J : ℝ)+(M J : ℝ))*m^3 +
          3*(Z J : ℝ)*m^3 + 2*(Fintype.card V : ℝ)*m*(Z J : ℝ) := by
      dsimp only [m,s]
      exact_mod_cast hn
    rwa [← p.q_sq] at hn'
  have ht := p.tau_nonneg
  have hq := p.q_pos.le
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hbound : (holeDeficit J p.order : ℝ) ≤
      ((25289/1000)*p.τ+(5093/250)*p.τ^3)*p.q^7 := by
    calc
      _ ≤ _ := h
      _ ≤ 2*((11/10)*p.q)*(((11/10)*p.q)^3)*(5*p.τ*p.q^3) +
          2*((11/10)*p.q)*(((11/10)*p.q)^2)*(2*p.τ^3*p.q^4) +
          2*(4*p.τ*p.q^4+p.τ^3*p.q^4)*(((11/10)*p.q)^3) +
          3*(2*p.τ^3*p.q^4)*(((11/10)*p.q)^3) +
          2*p.q^2*((11/10)*p.q)*(2*p.τ^3*p.q^4) := by
        gcongr
      _ = _ := by ring
  have hcube : p.τ^3 ≤ p.τ/400 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht p.small 2) ht
    nlinarith
  have hf : (25289/1000)*p.τ+(5093/250)*p.τ^3 ≤ 26*p.τ := by nlinarith
  exact hbound.trans (mul_le_mul_of_nonneg_right hf (pow_nonneg hq 7))

end BoundaryCriterionDepFanoWeakPair
