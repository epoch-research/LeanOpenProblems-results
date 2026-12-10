import Submission.RollBad26
import Submission.RollTape10
/-! Pure product grid upper bound for exceptional labels; no signed cancellation needed. -/
namespace Erdos66.Roll.BadMean26
open Finset

private theorem projection_le {p : ℕ} [NeZero p] (T : Finset (ZMod p × ZMod p))
    (h : ∀ a ∈ T, ∀ b ∈ T, a.1 = b.1 → a.2 = b.2) : T.card ≤ p := by
  simpa using (card_le_card_of_injOn (t:=univ) Prod.fst (by simp [Set.MapsTo])
    (by intro a ha b hb he; exact Prod.ext he (h a ha b hb he)) : T.card ≤ univ.card)

private theorem plane_pair_two {F : Type*} [Field F] (T : Finset (F×F)) (u v X Y : F)
    (hu : u ≠ 0) (hn : u+v ≠ 0)
    (h : ∀ a ∈ T, a.2 * u = a.1 ^ 2 ∧ (Y-a.2)*v = (X-a.1)^2) : T.card ≤ 2 := by
  have unique {a b : F×F} (ha : a ∈ T) (hb : b ∈ T) (he : a.1=b.1) : a=b := by
    refine Prod.ext he <| mul_right_cancel₀ hu ?_
    rw [(h a ha).1,(h b hb).1,he]
  have quad {a : F×F} (ha : a ∈ T) : (u+v)*a.1^2 - (2*u*X)*a.1 + u*X^2-u*v*Y = 0 := by
    linear_combination -v*(h a ha).1 - u*(h a ha).2
  have pair {a b : F×F} (ha : a ∈ T) (hb : b ∈ T) (he : a ≠ b) :
      (u+v)*(a.1+b.1) = 2*u*X := by
    have he' : a.1-b.1 ≠ 0 := sub_ne_zero.mpr (fun heq => he (unique ha hb heq))
    have h0 : (a.1-b.1)*((u+v)*(a.1+b.1) - 2*u*X) = 0 := by
      linear_combination quad ha - quad hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left he')
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hbad
  have he := mul_left_cancel₀ hn ((pair ha hb hab).trans (pair ha hc hac).symm)
  exact hbc (unique hb hc (add_left_cancel he))

private def eqs (M : Model) (t s i j c : ℕ) (z x : ZMod (M.p c) × ZMod (M.p c)) : Prop :=
  (c ∈ M.wall t → x.2*(M.slope c i: ZMod (M.p c)) = x.1^2) ∧
  (c ∈ M.wall s → (z.2-x.2)*(M.slope c j:ZMod (M.p c)) = (z.1-x.1)^2)

local instance pPrime (M : Model) (c : ℕ) : Fact (M.p c).Prime := ⟨M.prime_p c⟩

open scoped Classical in
private theorem cell_bound (M : Model) (t s i j c : ℕ) (z : ZMod (M.p c) × ZMod (M.p c))
    (ha : c ∈ M.wall t → (M.slope c i:ZMod (M.p c)) ≠ 0)
    (hb : c ∈ M.wall s → (M.slope c j:ZMod (M.p c)) ≠ 0)
    (hn : c ∈ M.wall t ∩ M.wall s → (M.slope c i:ZMod (M.p c)) + (M.slope c j) ≠ 0) :
    ∑ x : ZMod (M.p c) × ZMod (M.p c), (if eqs M t s i j c z x then 1 else 0) ≤
      planeCap M t s c := by
  classical
  rw [← card_filter]
  by_cases h₁ : c ∈ M.wall t <;> by_cases h₂ : c ∈ M.wall s
  · simp only [planeCap, h₁, h₂, mem_inter, and_self, if_true, mul_one]
    apply plane_pair_two _ _ _ z.1 z.2 (ha h₁) (hn (mem_inter.mpr ⟨h₁,h₂⟩))
    intro x hx; exact ⟨(mem_filter.mp hx).2.1 h₁,(mem_filter.mp hx).2.2 h₂⟩
  · simp only [planeCap, h₁, h₂, mem_inter, and_false, if_true, if_false, one_mul]
    apply projection_le; intro a ha' b hb' he
    apply mul_right_cancel₀ (ha h₁)
    rw [(mem_filter.mp ha').2.1 h₁,(mem_filter.mp hb').2.1 h₁,he]
  · simp only [planeCap, h₁, h₂, mem_inter, false_and, if_true, if_false, one_mul,mul_one]
    apply projection_le; intro a ha' b hb' he
    suffices z.2-a.2=z.2-b.2 by exact sub_right_inj.mp this
    apply mul_right_cancel₀ (hb h₂)
    rw [(mem_filter.mp ha').2.2 h₂,(mem_filter.mp hb').2.2 h₂,he]
  · simp only [planeCap, h₁, h₂, mem_inter, false_and, if_false, one_mul]
    simpa using card_filter_le univ (eqs M t s i j c z)

variable (M : Model)

/-- Elementary slope conditions only on the two relevant charts. -/
structure SlopeOK (t s : ℕ) : Prop where
  left : ∀ c ∈ M.wall t, ∀ i < M.k t, (M.slope c i : ZMod (M.p c)) ≠ 0
  right : ∀ c ∈ M.wall s, ∀ j < M.k s, (M.slope c j : ZMod (M.p c)) ≠ 0
  common : ∀ c ∈ M.wall t ∩ M.wall s, ∀ i < M.k t, ∀ j < M.k s,
    (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0

private theorem pU (u : ℕ) : 0 < M.U u := by
  induction u with
  | zero => exact M.seed_pos
  | succ u ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _)

local instance unz (M : Model) (u : ℕ) : NeZero (M.U u) := ⟨(pU M u).ne'⟩

private abbrev γ (u d : ℕ) :=
  (i : Fin d) → ZMod (M.p (u+i)) × ZMod (M.p (u+i))

open scoped Classical in
private noncomputable def gridF {u d : ℕ} (t s i j : ℕ) (z : γ M u d) : ℕ :=
  ∑ y : γ M u d, ∏ l : Fin d, if eqs M t s i j (u+l) (z l) (y l) then 1 else 0

private theorem gridF_bound {u d t s i j : ℕ} (z : γ M u d) (hi : i < M.k t)
    (hj : j < M.k s) (ho : SlopeOK M t s) :
    gridF M t s i j z ≤ ∏ c ∈ Ico u (u+d), planeCap M t s c := by
  classical
  unfold gridF
  rw [← Fintype.prod_sum (fun (l : Fin d) (y : ZMod (M.p (u+l)) × ZMod (M.p (u+l))) =>
    (if eqs M t s i j (u+l) (z l) y then 1 else 0 : ℕ))]
  calc
    _ ≤ ∏ l : Fin d, planeCap M t s (u+l) :=
      prod_le_prod' (fun l _ => cell_bound M t s i j (u+l) (z l)
        (fun h => ho.left _ h _ hi) (fun h => ho.right _ h _ hj)
        (fun h => ho.common _ h _ hi _ hj))
    _ = _ := by rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
      Fin.prod_univ_eq_prod_range (fun c => planeCap M t s (u+c)) d]

/-- Factorization of the bad-label tube into prefix and plane counts. -/
private theorem gridWeight_sum {u d t s : ℕ} (S : Finset (ℕ×ℕ)) (z : WallGrid M u d) :
    ∑ a : WallGrid M u d, M.gridWeight u d t s (fun i j => (i,j)∈S) a (z-a) =
      ((∑ r : ZMod (M.U u), if (r.val % M.k t,(z.1-r).val % M.k s) ∈ S then
        gridF M t s (r.val%M.k t) ((z.1-r).val%M.k s) z.2 else 0 : ℕ) : ℤ) := by
  classical
  rw [Fintype.sum_prod_type, Nat.cast_sum]
  apply sum_congr rfl; intro r hr
  by_cases hb : (r.val%M.k t,(z.1-r).val%M.k s) ∈ S
  · simp only [hb,if_true,gridF,Nat.cast_sum]; apply sum_congr rfl; intro y hy
    rw [prod_boole]; simp only [mem_univ, forall_const, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
    unfold Model.gridWeight Model.gridRaw Model.gridLabel eqs
    have hcond : ((∀ l : Fin d, u+l ∈ M.wall t → (y l).2*↑(M.slope (u+l) (r.val % M.k t))=(y l).1^2) ∧
        (∀ l : Fin d, u+l ∈ M.wall s → ((z.2 l).2-(y l).2)*↑(M.slope (u+l) ((z.1-r).val%M.k s))=((z.2 l).1-(y l).1)^2) ∧
        (r.val%M.k t,(z.1-r).val%M.k s) ∈ S) ↔
        ∀ l : Fin d, eqs M t s (r.val%M.k t) ((z.1-r).val%M.k s) (u+l) (z.2 l) (y l) := by
      simp only [eqs, forall_and, hb, and_true]
    split_ifs <;> try rfl
    · rename_i h1 h2; exact (h2 (hcond.mp h1)).elim
    · rename_i h1 h2; exact (h1 (hcond.mpr h2)).elim
  · simp only [hb,if_false, Nat.cast_zero]
    apply sum_eq_zero; intro y hy
    unfold Model.gridWeight Model.gridLabel
    exact if_neg (fun h => hb h.2.2)

/-- Pure normalized complete-grid estimate, uniform in every perturbed target `z`.
This uses actual `Model.gridWeight` and actual natural-label `Model.collision`.
Denominator-free integer form for transferring through buffer weights. -/
theorem gridWeight_norm {n t s K B u d : ℕ} (hK : 0<K) (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K)
    (hc : CollisionBound M t s B) (hk : M.k t ∣ M.U u) (ho : SlopeOK M t s)
    (ht : M.wall t ⊆ Ico u (u+d)) (hs : M.wall s ⊆ Ico u (u+d)) (z : WallGrid M u d) :
    (∑ a : WallGrid M u d, M.gridWeight u d t s
      (fun i j => (i,j)∈labelSet M n t s K) a (z-a)) * M.k t * M.den t * M.den s ≤
       (16 * (M.wall t ∩ M.wall s).card * B * 2 ^ (M.wall t ∩ M.wall s).card * M.U u *
         ∏ c ∈ Ico u (u+d), M.p c^2 : ℕ) := by
  rw [gridWeight_sum]
  exact_mod_cast grid_count_norm M hK h₁ h₂ hc hk _ ht hs z.1
    (fun r => gridF M t s (r.val%M.k t) ((z.1-r).val%M.k s) z.2) (fun r =>
      gridF_bound M z.2 (Nat.mod_lt _ (M.k_pos t)) (Nat.mod_lt _ (M.k_pos s)) ho)

end Erdos66.Roll.BadMean26
