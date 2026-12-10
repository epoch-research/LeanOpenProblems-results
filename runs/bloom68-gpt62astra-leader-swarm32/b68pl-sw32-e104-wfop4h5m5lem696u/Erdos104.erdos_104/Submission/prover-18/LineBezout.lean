import Submission.LineVertical

/-! # Uniform pair overlap from the resultant -/
noncomputable section
open Polynomial
namespace Erdos104.LineQuartic

variable {F : Type*} [Field F]

/-- Elementary Sylvester determinant degree bound. -/
private lemma res_le {f g : F[X][X]} {d : ℕ} (m n : ℕ) (hf : ∀i, (f.coeff i).natDegree≤d)
    (hg : ∀i, (g.coeff i).natDegree≤d) : (f.resultant g m n).natDegree ≤ (m+n)*d := by
  classical
  have entry (i j : Fin (m+n)) : ((f.sylvester g m n) i j).natDegree≤d := by
    induction j using Fin.addCases with
    | left j => simp only [sylvester,Matrix.of_apply,Fin.addCases_left]; split_ifs <;> simp [hg]
    | right j => simp only [sylvester,Matrix.of_apply,Fin.addCases_right]; split_ifs <;> simp [hf]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le; intro σ _
  refine (natDegree_smul_le ..).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (x : Fin (m+n)) (_ : x ∈ Finset.univ) => entry (σ x) x))

/-- Uses the actual finite x-fiber bound, avoiding primitivity or vertical-fiber hypotheses on the polys. -/
lemma overlap [DecidableEq F] {f g : F[X][X]} {d : ℕ}
    (ic : IsCoprime (f.map (algebraMap F[X] (RatFunc F))) (g.map (algebraMap F[X] (RatFunc F))))
    (hpos : f.natDegree ≠ 0)
    (hyf : f.natDegree≤d) (hyg : g.natDegree≤d)
    (hxf : ∀ i, (f.coeff i).natDegree≤d) (hxg : ∀ i, (g.coeff i).natDegree≤d)
    {β : Type*} (T : Finset β) (x y : β → F)
    (hT : ∀ t ∈ T, (f.eval (C (y t))).eval (x t)=0 ∧ (g.eval (C (y t))).eval (x t)=0)
    (hfiber : ∀ a, (T.filter (x · = a)).card≤d) : T.card ≤ d*((d+d)*d) := by
  classical
  let R := f.resultant g
  have hR : R ≠ 0 := by
    have he := resultant_ne_zero _ _ ic
    intro e; apply he
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective _) _,
      natDegree_map_eq_of_injective (RatFunc.algebraMap_injective _) _, resultant_map_map]
    change (algebraMap F[X] (RatFunc F)) R=0; rw [e,map_zero]
  have hD : R.natDegree≤(d+d)*d := (res_le _ _ hxf hxg).trans (Nat.mul_le_mul_right _ (Nat.add_le_add hyf hyg))
  have hc : ∀ t ∈ T, x t ∈ R.roots.toFinset := by
    intro t ht; rw [Multiset.mem_toFinset,mem_roots hR]
    obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hpos)
    obtain ⟨hf,hg⟩ := hT t ht
    have := congrArg (fun P : F[X][X] => (P.eval (C (y t))).eval (x t)) he
    simpa [hf,hg,eq_comm] using this
  exact (Finset.card_le_mul_card_image_of_maps_to (s:=T) (t:=R.roots.toFinset) (f:=x) hc d (fun a _ => hfiber a)).trans
    (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hD)))

private lemma const_coeff_deg (u : ℂ) (n k : ℕ) : (((X+C (C u))^n : ℂ[X][X]).coeff k).natDegree=0 := by
  rw [coeff_X_add_C_pow,← map_pow, ← C_eq_natCast (n:=n.choose k), ← map_mul, natDegree_C]

lemma H_deg_y {u v s w : ℝ} (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) : (H (u:ℂ) v s w).natDegree=4 := by
  obtain ⟨ξ,_,hh⟩ := lead_times_const_simple u v s w hd hv hw
  have h : E₂ (u:ℂ) v s w ≠ 0 := by intro e; simp [e] at hh
  change ((core _ _ _ _).taylor _).natDegree=4
  rw [natDegree_taylor]; unfold core; compute_degree!

lemma L_deg_y (u v w : ℝ) : (L (u:ℂ) v w).natDegree=2 := by
  have h : Na (u:ℂ) v w ≠ 0 := by
    have hz : (Na (u:ℂ) v w).natDegree = 2 := by unfold Na base; compute_degree!
    intro e; simp [e] at hz
  rw [L,natDegree_taylor]; compute_degree!

lemma H_deg_x (u v s w : ℂ) (k : ℕ) : ((H u v s w).coeff k).natDegree≤4 := by
  have h2 : (E₂ u v s w).natDegree ≤ 4 := by unfold E₂ e b A; compute_degree
  have h1 : (E₁ u v s w).natDegree ≤ 4 := by unfold E₁ f E₂ e b A; compute_degree
  have h0 : (E₀ u v s w).natDegree ≤ 4 := by unfold E₀ f E₂ e b A; compute_degree
  change ((taylor (-C s) (core u v s w)).coeff k).natDegree ≤ 4
  simp only [core,map_add,taylor_mul,taylor_C,taylor_X_pow,coeff_add,coeff_C_mul]
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · apply natDegree_mul_le.trans; rw [← map_neg,const_coeff_deg,add_zero]; exact h2
  · apply natDegree_mul_le.trans; rw [← map_neg,const_coeff_deg,add_zero]; exact h1
  · rw [coeff_C]; split_ifs <;> simp [h0]

lemma L_deg_x (u v w : ℂ) (k : ℕ) : ((L u v w).coeff k).natDegree≤2 := by
  have ha : (Na u v w).natDegree ≤ 2 := by unfold Na base; compute_degree
  have hb : (Nb u v w).natDegree ≤ 2 := by unfold Nb base; compute_degree
  simp only [L,map_add,taylor_mul,taylor_C,taylor_X_pow,coeff_add,coeff_C_mul]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · apply natDegree_mul_le.trans; rw [← map_neg,const_coeff_deg,add_zero]; exact ha
  · rw [coeff_C]; split_ifs <;> simp [hb]

end Erdos104.LineQuartic
