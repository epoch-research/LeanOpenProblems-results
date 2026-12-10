import Submission.ShadowMarkedRestrict

/-! Rescale the two finite window budgets and select *one* pole with a
positive surplus of cubic mass after paying its incompatible-pair costs. -/
namespace Shadow713.Marked
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset (V × V)} (p : Prescription G R)

/-- The coefficient left after the first cutoff and the fixed coloring. -/
def sourceCoeff (ε : ℝ) := ε^2 / 6250

theorem source_mass {k D ε η : ℝ} {d L : ℕ} (hk : 1 ≤ k) (hD : 0 < D) (hε : 0 < ε) (hη : 0 ≤ η)
    (hn : (Fintype.card V : ℝ) ≤ k^3) (hd : ∀ v, deg G v ≤ d) (hd' : (d:ℝ) ≤ D*k)
    (hR : ε*k^5 ≤ R.card) (hu : (tail3 G L : ℝ) ≤ η*k^6)
    (heta : 2*η*D ≤ ε^2/4) (hlow : D^3 + 2*D^2 ≤ ε^2/4*k) :
    ∃ c : V → Fin 5, sourceCoeff ε*k^7 ≤ ∑ oz : V × V, ((block p L c oz.1 oz.2).card : ℝ) := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hm : ε^2*k^7 ≤ (wedges R).card := by
    apply le_of_mul_le_mul_left (a := k^3) _ (by positivity)
    calc k^3*(ε^2*k^7) = (ε*k^5)^2 := by ring
         _ ≤ (R.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hR _
         _ ≤ _ := wedge_lower
         _ ≤ _ := by gcongr
  have hr : (R.card : ℝ) ≤ k^3*(D*k)^2 := by
    calc _ ≤ (Fintype.card V : ℝ)*(d:ℝ)^2 := by exact_mod_cast marked_count p hd
         _ ≤ _ := by gcongr
  have hs : ((wedges R).card : ℝ) ≤ (kept p L).card + Fintype.card V*(d:ℝ)^3 + 2*R.card + 2*(tail3 G L*(d:ℝ)) := by exact_mod_cast source_budget p hd L
  have hc : (Fintype.card V : ℝ)*(d:ℝ)^3 + 2*R.card + 2*(tail3 G L*(d:ℝ)) ≤ ε^2/2*k^7 := by
    calc _ ≤ k^3*(D*k)^3 + 2*(k^3*(D*k)^2) + 2*(η*k^6*(D*k)) := by gcongr
         _ = D^3*k^6 + 2*D^2*k^5 + (2*η*D)*k^7 := by ring
         _ ≤ D^3*k^6 + 2*D^2*k^6 + (ε^2/4)*k^7 := by gcongr; norm_num
         _ = (D^3+2*D^2)*k^6 + (ε^2/4)*k^7 := by ring
         _ ≤ ε^2/4*k*k^6 + (ε^2/4)*k^7 := by gcongr
         _ = _ := by ring
  obtain ⟨c,hc'⟩ := source_cut p L; refine ⟨c,le_trans ?_ hc'⟩
  dsimp [sourceCoeff]; linarith only [hc,hs,hm]

def switchLow (b L : ℕ) (D : ℝ) := (b:ℝ)^2 * (D*L) * (2*(D*L)*L)
def switchTail (b L : ℕ) (D : ℝ) := (b:ℝ)^2 * (D*L) * (D^2*L)

/-- The bound includes small blocks: their sampling inequality is used
without dividing by their size. -/
theorem select_pole [Nonempty V] {k D a η : ℝ} {b d L T : ℕ} {c : V → Fin 5}
    (hk : 0 < k) (hD : 0 < D) (ha : 0 < a) (hη : 0 ≤ η)
    (hn : (Fintype.card V : ℝ) ≤ k^3) (hd : ∀ v, deg G v ≤ d) (hd' : (d:ℝ) ≤ D*k)
    (hsum : a*k^7 ≤ ∑ oz : V × V, ((block p L c oz.1 oz.2).card : ℝ)) (hu : (tail3 G T : ℝ) ≤ η*k^6)
    (heta : switchTail b L D*η ≤ a^3/4) (hlow : switchLow b L D ≤ a^3/4*k) :
    ∃ o, let A := atPole p L c o
      a^3/2*k^6 + (b:ℝ)^2*(d*L : ℕ)*∑ z, ((A.bad T z).card : ℝ) ≤ ∑ z, ((A.S z).card : ℝ)^3 := by
  let s (oz : V × V) : ℝ := (block p L c oz.1 oz.2).card
  let f (oz : V × V) : ℝ := (fails p L T c oz.1 oz.2).card
  have hc : a^3*k^9 ≤ ∑ oz, s oz^3 := by
    have hh := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (V × V))) (f := s) (fun i _ ↦ Nat.cast_nonneg _) 2
    apply le_of_mul_le_mul_left (a := k^12) _ (by positivity)
    calc k^12*(a^3*k^9) = (a*k^7)^3 := by ring
         _ ≤ (∑ oz, s oz)^3 := pow_le_pow_left₀ (by positivity) hsum 3
         _ ≤ _ := hh
         _ ≤ ((k^3*k^3)^2)*∑ oz, s oz^3 := by simp only [card_univ,Fintype.card_prod,Nat.cast_mul]; gcongr
         _ = _ := by ring
  have hfail : ∑ oz, f oz ≤ (Fintype.card V : ℝ)^2*(2*((d:ℝ)*L)*L) + tail3 G T*((d:ℝ)^2*L) := by
    dsimp only [f]; exact_mod_cast fail_budget p (L := L) (T := T) (c := c) hd
  let B := (b:ℝ)^2 * (d*L : ℕ)
  have hB : B ≤ (b:ℝ)^2*((D*k)*L) := by dsimp [B]; push_cast; gcongr
  have hcost : B*(∑ oz, f oz) ≤ a^3/2*k^9 := by
    calc _ ≤ ((b:ℝ)^2*((D*k)*L)) * ((k^3)^2*(2*((D*k)*L)*L) + (η*k^6)*((D*k)^2*L)) := by
            apply mul_le_mul hB _ (sum_nonneg fun i _ ↦ Nat.cast_nonneg _) (by positivity)
            refine hfail.trans ?_; gcongr
         _ = switchLow b L D*k^8 + (switchTail b L D*η)*k^9 := by unfold switchLow switchTail; ring
         _ ≤ a^3/4*k*k^8 + a^3/4*k^9 := by gcongr
         _ = _ := by ring
  have htotal : ∑ _o : V, a^3/2*k^6 ≤ a^3/2*k^9 := by
    simp only [sum_const,nsmul_eq_mul,card_univ]; calc _ ≤ k^3*(a^3/2*k^6) := by gcongr
                                                       _ = _ := by ring
  have hw : ∑ o, (a^3/2*k^6 + B*∑ z, f (o,z)) ≤ ∑ o, ∑ z, s (o,z)^3 := by
    rw [sum_add_distrib,← mul_sum (a := B),← Fintype.sum_prod_type f,← Fintype.sum_prod_type (fun oz ↦ s oz^3)]
    linarith only [htotal,hcost,hc]
  obtain ⟨o,_,h⟩ := exists_le_of_sum_le univ_nonempty hw; refine ⟨o,?_⟩
  simp only [atPole_bad,atPole_card]; exact h

end
end Shadow713.Marked
