import Submission.Proof.RectangleIncidenceGaps

/-! # Uniform zero-dimensional measured projections for existential sign tests

Countability (not assumed finiteness or discreteness) suffices. Strict signs
are encoded with real slack coordinates. The output may be a projection of a
positive-dimensional nonclosed witness set. -/
namespace Audit104.RectangleIncidence
noncomputable section
open PacketBlock MvPolynomial Set Finset
open scoped Classical
variable {v A I : Type*} [Fintype v] [Fintype A] [Fintype I]

private def condVal (s : SignType) (p w : ℝ) : ℝ :=
  match s with | .zero => p | .pos => p*w^2-1 | .neg => p*w^2+1

private theorem cond_spec (s : SignType) (p : ℝ) : SignType.sign p = s ↔ ∃ w, condVal s p w = 0 := by
  have pos (x : ℝ) : 0 < x ↔ ∃ w : ℝ, x*w^2 = 1 := by
    constructor
    · intro hx; refine ⟨(Real.sqrt x)⁻¹,?_⟩; rw [inv_pow,Real.sq_sqrt hx.le,mul_inv_cancel₀ hx.ne']
    · rintro ⟨w,hw⟩; by_contra! h; linarith only [hw,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg w)]
  cases s with
  | zero => simp [condVal]
  | pos => simpa only [SignType.pos_eq_one,sign_eq_one_iff,condVal,sub_eq_zero] using pos p
  | neg => simp only [SignType.neg_eq_neg_one,sign_eq_neg_one_iff,condVal,← neg_pos, pos (-p),neg_mul]; congr! 2 with w; constructor <;> intro h <;> linarith only [h]

private def atom (p : Pol v) (a : A) (s : SignType) : Pol (v ⊕ A) :=
  match s with | .zero => rename Sum.inl p | .pos => rename Sum.inl p * X (.inr a)^2 - 1
               | .neg => rename Sum.inl p * X (.inr a)^2 + 1

omit [Fintype v] [Fintype A] in
private theorem eval_atom (y : Pt (v ⊕ A)) (p : Pol v) (a : A) (s : SignType) :
    eval y (atom p a s) = condVal s (eval (y ∘ Sum.inl) p) (y (.inr a)) := by
  cases s <;> simp [atom,condVal,eval_rename]

/-- Format bound: exponential in the fixed numbers of tests/witness slots,
independent of the coefficients and of any finite sampling lists. -/
def projectionPrice (v A d : ℕ) := 3^A * (4*(d+2)+1)^(v+A+1)

theorem countable_projection (p : A → Pol v) (d : ℕ) (hd : ∀ a, (p a).totalDegree ≤ d)
    (R : Pt v → Prop) (hR : ∀ x y, R x → (∀ a, SignType.sign (eval y (p a)) = SignType.sign (eval x (p a))) → R y)
    (j : v) (hc : ((fun y ↦ y j) '' {y | R y}).Countable) (t : I → Pt v) (ht : ∀ i, R (t i))
    (hi : Function.Injective fun i ↦ t i j) : Fintype.card I ≤ projectionPrice (Fintype.card v) (Fintype.card A) d := by
  classical
  let N := (4*(d+2)+1)^(Fintype.card v+Fintype.card A+1)
  let W i a := SignType.sign (eval (t i) (p a))
  by_contra! hl
  have cardWord : Fintype.card (A → SignType) = 3^Fintype.card A := by rw [Fintype.card_fun]; rfl
  obtain ⟨s,hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := W) (n := N) (by simpa only [cardWord,N,projectionPrice] using hl)
  let T := univ.filter fun i ↦ W i=s
  have H (i : T) (a : A) : SignType.sign (eval (t i) (p a)) = s a := congrFun (mem_filter.mp i.2).2 a
  obtain ⟨i₀,hi₀⟩ := Finset.card_pos.mp ((Nat.zero_le N).trans_lt hs)
  let ref : T := ⟨i₀,hi₀⟩
  let P := ∑ a, (atom (p a) a (s a))^2
  have spec (y : Pt (v ⊕ A)) : eval y P = 0 ↔ ∀ a, condVal (s a) (eval (y ∘ Sum.inl) (p a)) (y (.inr a)) = 0 := by
    simp only [P,map_sum,map_pow,eval_atom]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp
  choose w hw using fun (i : T) a ↦ (cond_spec ..).mp (H i a)
  let U (i : T) := Sum.elim (t i) (w i)
  have Hz (i : T) : eval (U i) P = 0 := (spec _).mpr (hw i)
  have inj : Function.Injective (fun i : T ↦ U i (.inl j)) := hi.comp Subtype.val_injective
  have h := zero_projection_count P (.inl j) _ hc (fun y hy ↦
    ⟨y ∘ Sum.inl,hR _ _ (ht ref) (fun a ↦ ((cond_spec ..).mpr ⟨_,(spec y).mp hy a⟩).trans (H ref a).symm),rfl⟩) U Hz inj
  have degAtom (a : A) : (atom (p a) a (s a)).totalDegree ≤ d+2 := by
    have hp := (totalDegree_rename_le (Sum.inl : v → v ⊕ A) (p a)).trans (hd a)
    have hm : (rename Sum.inl (p a)*(X (.inr a) : Pol (v ⊕ A))^2).totalDegree ≤ d+2 :=
      (totalDegree_mul ..).trans (Nat.add_le_add hp (by simp))
    cases s a with
    | zero => exact hp.trans (Nat.le_add_right ..)
    | pos => exact (totalDegree_sub ..).trans (max_le hm (by simp))
    | neg => exact (totalDegree_add ..).trans (max_le hm (by simp))
  have degP : P.totalDegree ≤ 2*(d+2) := totalDegree_finsetSum_le fun a _ ↦
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (degAtom a))
  simp only [Fintype.card_coe,Fintype.card_sum] at h
  apply hs.not_ge (h.trans (Nat.pow_le_pow_left (by omega) _))

/-- Set-level version; `encard` also rules out *infinite* sets. -/
theorem encard_of_samples {α : Type*} {s : Set α} {N : ℕ}
    (h : ∀ t : Finset α, ↑t ⊆ s → t.card ≤ N) : s.encard ≤ N := by
  by_contra! hl
  have hh : (N : ℕ∞)+1 ≤ s.encard := Order.add_one_le_of_lt hl
  obtain ⟨t,ht,he⟩ := Set.exists_subset_encard_eq hh
  have hf : t.Finite := finite_of_encard_le_coe (k := N+1) (by simpa only [Nat.cast_add,Nat.cast_one] using he.le)
  have he' : hf.toFinset.card = N+1 := by exact_mod_cast (hf.encard_eq_coe_toFinset_card.symm.trans he)
  have := h hf.toFinset (by simpa only [hf.coe_toFinset] using ht); omega

end
end Audit104.RectangleIncidence
