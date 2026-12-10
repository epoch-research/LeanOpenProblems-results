import Submission.Erdos713.BoolGridData

/-! Counting seeds whose three directions have nearly regular degree. -/

namespace Erdos713.BoolNet
open scoped Classical
variable {X : Type*} [Fintype X]

/-- Degrees of vertices eligible as directions of a seed. -/
def RegVert (Q : SimpleGraph X) (q : ℝ) (v : X) : Prop :=
  (Dg Q v:ℝ) ∈ Set.Icc ((1 - 1/10^32)*q) ((1 + 1/10^32)*q)

namespace SeedCount

noncomputable def neighborsIn (Q : SimpleGraph X) (R : Finset X) (i : X) : Finset X :=
  R.filter (Q.Adj i)

lemma sum_neighborsIn (Q : SimpleGraph X) (R : Finset X) :
    (∑ i, ((neighborsIn Q R i).card:ℝ)) = ∑ v ∈ R, (Dg Q v:ℝ) := by
  classical
  calc
    _ = ∑ i, ∑ v ∈ R, if Q.Adj i v then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_boole (Q.Adj i) R).symm
    _ = ∑ v ∈ R, ∑ i, if Q.Adj i v then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [Q.adj_comm (v := v), Dg, N, Finset.sum_boole]

lemma descending_lower (q : ℝ) (hq : 120 ≤ q) (m : ℕ) :
    (2/5:ℝ) * q^2 * ((m:ℝ)-(2/3:ℝ)*q) ≤ (m.descFactorial 3 : ℝ) := by
  have hq0 : 0 ≤ q := by linarith
  by_cases hm : (m:ℝ) ≤ (2/3:ℝ)*q
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hm)).trans
      (Nat.cast_nonneg _)
  · have h2 : 2 ≤ m := by
      have hv : 2 ≤ (m:ℝ) := by linarith
      exact_mod_cast hv
    have h1 : 1 ≤ m := by omega
    have hx : (13/20:ℝ) * q ≤ (m:ℝ)-2 := by linarith
    have hy : (13/20:ℝ) * q ≤ (m:ℝ)-1 := by linarith
    have hprod : (2/5:ℝ)*q^2 ≤ ((m:ℝ)-2)*((m:ℝ)-1) := calc
      _ ≤ ((13/20:ℝ)*q)*((13/20:ℝ)*q) := by nlinarith [sq_nonneg q]
      _ ≤ _ := mul_le_mul hx hy (by positivity) (by linarith)
    calc
      _ ≤ (2/5:ℝ)*q^2*(m:ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((m:ℝ)-2)*((m:ℝ)-1))*(m:ℝ) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := by
        simp [Nat.descFactorial_succ, Nat.cast_sub h2, Nat.cast_sub h1, mul_assoc]

lemma many_triples (Q : SimpleGraph X) (q : ℝ) (hq : 120 ≤ q) (R : Finset X)
    (hR : (999:ℝ)/1000 * Fintype.card X ≤ (R.card:ℝ))
    (hdeg : ∀ v ∈ R, RegVert Q q v) :
    (Fintype.card X:ℝ)*q^3 ≤ 8 * ∑ i : X, ((neighborsIn Q R i).card.descFactorial 3 : ℝ) := by
  have hq0 : 0 ≤ q := by linarith
  have hs : (999:ℝ)/1000*(Fintype.card X)*((999:ℝ)/1000*q) ≤
      ∑ i, ((neighborsIn Q R i).card : ℝ) := calc
    _ ≤ R.card*((999:ℝ)/1000*q) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = ∑ _v ∈ R, (999:ℝ)/1000*q := by simp
    _ ≤ ∑ v ∈ R, (Dg Q v:ℝ) := Finset.sum_le_sum fun v hv => by
      have := (hdeg v hv).1
      linarith
    _ = _ := (sum_neighborsIn Q R).symm
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun i _ => descending_lower q hq (neighborsIn Q R i).card)
  rw [←Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hb
  have hsq0 : 0 ≤ (2/5:ℝ) * q^2 := by positivity
  have aux := mul_le_mul_of_nonneg_left hs hsq0
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) (pow_nonneg hq0 3)]

/-- An anchor and an injection of three labels into its regular neighbors give a seed. -/
noncomputable def seedEmb (Q : SimpleGraph X) (R : Finset X) :
    (Σ ℓ : X, Fin 3 ↪ (neighborsIn Q R ℓ)) ↪ Seed Q where
  toFun := fun ⟨ℓ, f⟩ => {
    inf := ℓ
    v := f 0
    h := f 1
    d := f 2
    Iv := (Finset.mem_filter.mp (f 0).2).2.symm
    Ih := (Finset.mem_filter.mp (f 1).2).2.symm
    Id := (Finset.mem_filter.mp (f 2).2).2.symm
    neVH := fun e => (by decide : (0:Fin 3) ≠ 1) (f.injective (Subtype.ext e))
    neVD := fun e => (by decide : (0:Fin 3) ≠ 2) (f.injective (Subtype.ext e))
    neHD := fun e => (by decide : (1:Fin 3) ≠ 2) (f.injective (Subtype.ext e)) }
  inj' := by
    rintro ⟨i,f⟩ ⟨j,g⟩ eq
    obtain rfl : i = j := congrArg Seed.inf eq
    suffices h : f = g by rw [h]
    apply Function.Embedding.ext
    intro k
    apply Subtype.ext
    fin_cases k
    · exact congrArg Seed.v eq
    · exact congrArg Seed.h eq
    · exact congrArg Seed.d eq

lemma pencil_regular (Q : SimpleGraph X) (q : ℝ) (hq : 10^35 ≤ q) (ℓ x : X)
    (hreg : RegVert Q q x) (hadj : Q.Adj ℓ x) :
    (1-1/10^31)*q ≤ ((pencil Q x ℓ).card:ℝ) ∧ ((pencil Q x ℓ).card:ℝ) ≤ (1+1/10^31)*q := by
  have hmem : ℓ ∈ N Q x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.symm⟩
  have hincr : ((pencil Q x ℓ).card:ℝ) + 1 = (Dg Q x:ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hmem
  rcases hreg with ⟨hl,hu⟩
  constructor <;> linarith

end SeedCount

/-- There are at least `q^5 / 8` ordered seeds with nearly regular pencils. -/
theorem regularSeeds (Q : SimpleGraph X) (q : ℝ) (hq : 10^35 ≤ q)
    (hcard : q^2 = (Fintype.card X:ℝ))
    (hbad : ((Finset.univ.filter (fun v => ¬ RegVert Q q v)).card:ℝ) ≤
      (Fintype.card X:ℝ)/10^6) :
    ∃ S : Finset (Seed Q), q^5 ≤ 8*(S.card:ℝ) ∧
    ∀ s∈S, ∀ dir, dir = s.v ∨ dir = s.h ∨ dir = s.d →
      (1-1/10^31)*q ≤ ((pencil Q dir s.inf).card:ℝ) ∧
      ((pencil Q dir s.inf).card:ℝ) ≤ (1+1/10^31)*q := by
  classical
  let R := Finset.univ.filter (RegVert Q q)
  have hR (x) (hx : x ∈ R) : RegVert Q q x := (Finset.mem_filter.mp hx).2
  have hsz : (999:ℝ)/1000 * Fintype.card X ≤ (R.card:ℝ) := by
    have h : (R.card:ℝ) + ((Finset.univ.filter (fun v => ¬ RegVert Q q v)).card:ℝ) =
        (Fintype.card X:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ) (RegVert Q q)).trans
        Finset.card_univ
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  let b := SeedCount.seedEmb Q R
  refine ⟨Finset.univ.map b, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_sigma]
    push_cast
    simp only [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    have hb := SeedCount.many_triples Q q (by linarith) R hsz hR
    rwa [← hcard, ←pow_add] at hb
  · intro s hs dir hd
    obtain ⟨⟨ℓ,f⟩, _, rfl⟩ := Finset.mem_map.mp hs
    have H (k : Fin 3) := Finset.mem_filter.mp (f k).2
    rcases hd with h|h|h <;> subst dir
    · exact SeedCount.pencil_regular Q q hq _ _ (hR _ (H 0).1) (H 0).2
    · exact SeedCount.pencil_regular Q q hq _ _ (hR _ (H 1).1) (H 1).2
    · exact SeedCount.pencil_regular Q q hq _ _ (hR _ (H 2).1) (H 2).2

end Erdos713.BoolNet
