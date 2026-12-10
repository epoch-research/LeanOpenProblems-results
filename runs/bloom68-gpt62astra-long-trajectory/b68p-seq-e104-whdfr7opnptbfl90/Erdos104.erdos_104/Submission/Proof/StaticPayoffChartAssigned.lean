import Submission.Proof.StaticPayoffChart
import Submission.Proof.StaticPayoffAssignment

/-! # Arbitrary physical assignments in a one-reading-per-site chart -/
namespace StaticPayoff
noncomputable section
open Finset Polynomial MesoPack MateGate PacketBlock PacketBlock.Velocity
open Audit104.VelocityReflect.Format
open scoped Classical

/-- Even constant functions are allowed, and no auxiliary coordinate has to
identify a physical pin. What is counted in this version is one actual site
per *distinct* auxiliary point `(x,y)`. -/
theorem chart_assigned_small (d : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ n₀ : ℕ, ∀ {T : Table} (M : Layout T), n₀ ≤ T.pins.card →
    ∀ (X Y : ℂ → ℂ) (P Q : ℂ → ℂ[X]), (∀ c, (P c).natDegree ≤ d) → (∀ c, (Q c).natDegree ≤ d) →
    ∀ S : Finset ℂ, S ⊆ T.sites → Set.InjOn (fun z ↦ (X (M.left z),Y (M.right z))) S →
    (∀ z ∈ S, chartRow (P (M.pivot z)) (Q (M.pivot z)) (X (M.left z)) (Y (M.right z))) →
    (S.card:ℝ) ≤ ε*(T.pins.card:ℝ)^2 := by
  obtain ⟨N,bound⟩ := assigned_small (4*(d+1)) (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε); have kp : 0<(K:ℝ) := lt_trans (by positivity) hK
  obtain ⟨q,hq⟩ := exists_nat_gt (8*K/ε)
  refine ⟨max q N,?_⟩; intro T M hn X Y P Q dp dq S hs inj ok
  let A := S.filter (fun z ↦ Nonconstant (P (M.pivot z)) (Q (M.pivot z)))
  let G := S.filter (fun z ↦ ¬Nonconstant (P (M.pivot z)) (Q (M.pivot z)))
  let R (c x y : ℂ) := Nonconstant (P c) (Q c) ∧ chartRow (P c) (Q c) x y
  choose f ha hd hfmt using fun c ↦ screened_format _ _ (dp c) (dq c)
  let embed (z : ℂ) := (pt (X (M.left z)),pt (Y (M.right z)))
  have inj' : Set.InjOn embed S := fun _ ha _ hb eq ↦ inj ha hb (congrArg (fun p : Plane × Plane ↦ (cx p.1,cx p.2)) eq)
  have a := bound M ((le_max_right ..).trans hn) (pt ∘ X) (pt ∘ Y) _ (fun c ↦ present (R c) (f c) (hfmt c))
    (fun c ↦ (tests_bound _).trans (Nat.mul_le_mul (ha c) (hd c))) (fun c ↦ screened_finite (P c) (Q c)) A ((filter_subset ..).trans hs)
    (inj'.mono (filter_subset ..)) (fun z hz ↦ ⟨(mem_filter.mp hz).2,ok _ (mem_filter.mp hz).1⟩)
  have chooseConst (c : ℂ) (h : ¬Nonconstant (P c) (Q c)) : ∃ y, P c = C y*Q c := by simpa [Nonconstant] using h
  let w c := if h : ¬Nonconstant (P c) (Q c) then (chooseConst c h).choose else 0
  have b := constant_bill M (pt ∘ X) (pt ∘ Y) (pt ∘ w) K G ((filter_subset ..).trans hs) (inj'.mono (filter_subset ..)) ?_
  · have b' : (G.card:ℝ)*K ≤ (T.pins.card:ℝ)^2+2*(K:ℝ)^2*T.pins.card := by exact_mod_cast b
    have hq' := hq.le.trans (Nat.cast_le.mpr ((le_max_left ..).trans hn))
    have hi := (div_le_iff₀ he).mp hq'; have hi' := (div_lt_iff₀ he).mp hK
    have g : (G.card:ℝ) ≤ ε/2*(T.pins.card:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ kp
      nlinarith only [b',mul_le_mul_of_nonneg_right hi'.le (sq_nonneg (T.pins.card:ℝ)),
        mul_le_mul_of_nonneg_right hi (mul_nonneg kp.le (Nat.cast_nonneg T.pins.card))]
    have eq : A.card+G.card=S.card := card_filter_add_card_filter_not _
    rw [← eq,Nat.cast_add]; linarith only [a,g]
  · intro z hz; obtain ⟨hs,nc⟩ := mem_filter.mp hz; obtain ⟨nz,eq⟩ := ok _ hs
    apply congrArg pt; dsimp only [w,Function.comp_apply]; rw [dif_pos nc]
    rw [(chooseConst _ nc).choose_spec,eval_mul,eval_C] at eq
    exact mul_right_cancel₀ nz eq.symm

end
end StaticPayoff
