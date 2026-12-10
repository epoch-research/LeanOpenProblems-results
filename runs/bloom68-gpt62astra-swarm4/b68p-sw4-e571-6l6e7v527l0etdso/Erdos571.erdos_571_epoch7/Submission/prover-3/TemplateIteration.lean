import Submission.TemplateBase
import Submission.TemplateRoute
import Submission.Reduction

/-! # Rational offsets and the ordinary finite graph endpoint

`Generated` records only the operations used to construct the template. Rational generation
uses division with negative remainder: for `0<a<b` write `(k+1)a = b+j` with `0≤j<a`.
Then `a/b = 1/(k+1-j/a)`, and the previous denominator is strictly smaller. -/

namespace E571.Template
open SimpleGraph Filter Asymptotics

/-- Exactly the closure of the rooted two-edge path under positive-length transformations. -/
inductive Generated : Template → Prop
  | initial : Generated base
  | next {F : Template} : Generated F → (k : ℕ) → (hk : 0 < k) → Generated (F.step k hk)

/-- A denominator-decreasing induction for all rational offsets in `[0,1)`, starting at zero. -/
theorem offset_induction {P : ℚ → Prop} (h₀ : P 0)
    (hs : ∀ (d : ℚ), 0 ≤ d → d < 1 → P d → ∀ k : ℕ, 0 < k → P (1 / (k+1-d)))
    (d : ℚ) (hd₀ : 0 ≤ d) (hd₁ : d < 1) : P d := by
  have ratios (b a : ℕ) (hab : a < b) : P ((a:ℚ)/b) := by
    induction b using Nat.strong_induction_on generalizing a with
    | h b ih =>
      rcases Nat.eq_zero_or_pos a with rfl|ha
      · simpa only [Nat.cast_zero,zero_div] using h₀
      let k := (b-1)/a
      let j := a-1 - (b-1)%a
      have hr : (b-1)%a < a := Nat.mod_lt _ ha
      have hj : j < a := by dsimp [j]; omega
      have hk : 0 < k := Nat.div_pos (by omega) ha
      have ident : b+j = (k+1)*a := by
        have he := Nat.mod_add_div (b-1) a
        dsimp [k,j]
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((b-1)/a) a]
        omega
      have ha' : (0:ℚ) < a := by exact_mod_cast ha
      have hb' : (0:ℚ) < b := by exact_mod_cast ha.trans hab
      have hj' : (j:ℚ)/a < 1 := (div_lt_one₀ ha').mpr (by exact_mod_cast hj)
      have hden : (0:ℚ) < k+1-(j:ℚ)/a := by linarith [Nat.cast_nonneg (α := ℚ) k]
      have eq : (a:ℚ)/b = 1/(k+1-(j:ℚ)/a) := by
        rw [div_eq_div_iff hb'.ne' hden.ne']
        have e : (b:ℚ) + j = ((k:ℚ)+1)*a := by exact_mod_cast ident
        field_simp
        nlinarith
      rw [eq]
      exact hs _ (by positivity) hj' (ih a hab j hj) k hk
  let a := d.num.toNat
  have ha : (a:ℤ) = d.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd₀)
  have ha' : (a:ℚ) = d.num := by exact_mod_cast ha
  have hden : (0:ℚ) < d.den := by exact_mod_cast d.den_pos
  have eq : (a:ℚ)/d.den = d := by rw [ha',Rat.num_div_den]
  rw [← eq,div_lt_one₀ hden] at hd₁
  exact eq ▸ ratios d.den a (by exact_mod_cast hd₁)

/-- Every requested offset is attained by a concrete finite template. -/
theorem exists_generated (d : ℚ) (h₀ : 0 ≤ d) (h₁ : d < 1) :
    ∃ F : Template, Generated F ∧ F.offset = d := by
  apply offset_induction (P := fun d => ∃ F : Template, Generated F ∧ F.offset = d) _ _ d h₀ h₁
  · exact ⟨base,.initial,base_offset⟩
  · rintro d _ _ ⟨F,hF,rfl⟩ k hk
    exact ⟨F.step k hk,.next hF k hk,F.step_offset k hk⟩

/-- Power-wise upper bound for the ordinary extremal number. -/
noncomputable def PowerUpper (F : Template) (t : ℕ) : Prop := IsBigO atTop
  (fun n : ℕ => (extremalNumber n (F.power t) : ℝ)) (fun n : ℕ => (n:ℝ)^(1 + (F.offset:ℝ)))

theorem base_upper (t : ℕ) : base.PowerUpper t := by
  simpa only [PowerUpper,base_offset,Rat.cast_zero,add_zero] using! base_power_upper t

/-- An upper transfer that is valid at each positive power can be iterated before choosing
which power supplies the lower bound. -/
theorem Generated.powerUpper {F : Template} (hF : Generated F)
    (transfer : ∀ (D : Template) (k : ℕ) (hk : 0 < k) (t : ℕ) (_ht : 0 < t),
      D.PowerUpper t → (D.step k hk).PowerUpper t) (t : ℕ) (ht : 0 < t) : F.PowerUpper t := by
  induction hF with
  | initial => exact base_upper t
  | next _ k hk ih => exact transfer _ k hk t ht ih

theorem exponent_eq (F : Template) : 1+(F.offset:ℝ) = 2-(F.u:ℝ)/F.b := by
  simp only [offset,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]; ring

/-- Plug in the result of `rpaste_lower F.graph F.roots_indep ... ...` literally. Its edge count
is the Fintype-cardinality of the actual edge subtype; its powers are definitionally `F.power`.
The resulting witness is on `Fin q` as in `Reduction`. -/
theorem realized_of_powers (F : Template) [Fintype F.graph.edgeSet]
    (upper : ∀ t : ℕ, 0 < t → F.PowerUpper t)
    (lower : ∃ t : ℕ, 0 < t ∧ IsBigO atTop
      (fun n : ℕ => (n:ℝ) ^ (2 - (Fintype.card F.Free : ℝ) / Fintype.card F.graph.edgeSet))
      (fun n : ℕ => (extremalNumber n (rpaste F.graph t) : ℝ))) :
    Erdos571.Realized (1+F.offset) := by
  obtain ⟨t,ht,hl⟩ := lower
  apply Erdos571.realized_of_graph (F.power_bipartite t)
  rw [Rat.cast_add,Rat.cast_one]
  refine ⟨upper t ht,?_⟩
  simpa only [F.exponent_eq,b,Nat.card_eq_fintype_card] using! hl

end E571.Template
