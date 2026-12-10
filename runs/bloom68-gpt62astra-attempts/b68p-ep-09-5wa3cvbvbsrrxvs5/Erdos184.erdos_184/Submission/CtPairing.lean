import Submission.CtBatches

/-! Enumerate each nonempty color class in cyclic order (using `Fin` indices). The tight
batch-size bound is stated separately from the more generous input bound in `Router`. -/
namespace EG.Ct
open Finset
open scoped Classical
noncomputable section
variable {A O : Type} [Fintype A] [Fintype O]

theorem pair_batch_tight (E : Finset (A × O)) (s M : ℝ) (b : ℕ) (hb : 0 < b)
    (ha : Fintype.card A ≤ b) (hs : s ≤ b) (he : (E.card : ℝ) ≤ M)
    (load : ∀ a, ((E.filter (fun e => e.1 = a)).card : ℝ) ≤ s/64) :
    ∃ T : Batching E b M, ∀ k, T.n k ≤ ⌈M / b⌉₊ := by
  classical
  obtain ⟨P⟩ := pairs E
  let a := max 1 ⌈M / b⌉₊
  have ap : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hc : ⌈M/b⌉₊ ≤ a := le_max_right ..
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans he
  have upper : M ≤ (⌈M/b⌉₊ : ℝ)*b := (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have sz : Fintype.card P.W ≤ ⌈M/b⌉₊ * b := P.finsize.trans (by exact_mod_cast he.trans upper)
  have vol : Fintype.card P.W ≤ b*a := (sz.trans (Nat.mul_le_mul_right _ hc)).trans_eq (Nat.mul_comm ..)
  obtain ⟨f,cap,proper⟩ := P.assign hb ap vol (P.conflict_bound hb ha hs load)
  let U (k : Fin (3*b)) := {w // f w = k}
  let n k := Fintype.card (U k)
  let enum : (Σ k, Fin (n k)) ≃ P.W := (Equiv.sigmaCongrRight (fun k => (Fintype.equivFin (U k)).symm)).trans (Equiv.sigmaFiberEquiv f)
  have color (k i) : f (enum ⟨k,i⟩) = k := ((Fintype.equivFin (U k)).symm i).property
  have tight (k) : n k ≤ ⌈M/b⌉₊ := by
    have nc : n k ≤ a := by simpa [n,U,Fintype.card_subtype] using cap k
    have nw : n k ≤ Fintype.card P.W := Fintype.card_subtype_le _
    by_cases pos : 0 < ⌈M/b⌉₊
    · simpa only [a,max_eq_right (show 1 ≤ ⌈M/b⌉₊ from pos)] using nc
    · have z : ⌈M/b⌉₊ = 0 := by omega
      rw [z,Nat.zero_mul] at sz; omega
  refine ⟨{ n := n, cap := ?_, tip := fun k i => P.tip (enum ⟨k,i⟩), mid := fun k i => P.mid (enum ⟨k,i⟩),
            tip_inj := ?_, mid_inj := ?_, rem := P.rem, rem_sub := P.rem_sub, rem_inj := P.rem_inj,
            link_inj := ?_, link_iff := ?_ }, tight⟩
  · intro k; have t : (n k : ℝ) ≤ ⌈M/b⌉₊ := by exact_mod_cast tight k
    linarith only [t,Nat.ceil_lt_add_one (div_nonneg hM bp.le)]
  · rintro k ⟨i,t⟩ ⟨j,u⟩ eq
    by_cases same : enum ⟨k,i⟩ = enum ⟨k,j⟩
    · obtain rfl : i=j := sigma_mk_injective (β := fun k => Fin (n k)) (enum.injective same)
      exact Prod.ext rfl (congrArg (fun wt : P.W × Bool => wt.2) (P.inj (a₁ := (enum ⟨k,i⟩,t)) (a₂ := (enum ⟨k,i⟩,u)) (Prod.ext eq rfl)))
    · exact (proper _ _ same ((color k i).trans (color k j).symm) (Or.inr ⟨t,u,eq⟩)).elim
  · intro k i j eq; by_contra hn
    exact proper _ _ (fun he => hn (sigma_mk_injective (β := fun k => Fin (n k)) (enum.injective he)))
      ((color k i).trans (color k j).symm) (Or.inl eq)
  · rintro ⟨w,t⟩ ⟨v,u⟩ eq
    have h := P.inj (a₁ := (enum w,t)) (a₂ := (enum v,u)) eq
    exact Prod.ext (enum.injective (congrArg Prod.fst h)) (congrArg (fun wt : P.W × Bool => wt.2) h)
  · intro e; rw [mem_sdiff,P.spec]; constructor
    · rintro ⟨w,t,h⟩; obtain ⟨⟨k,i⟩,rfl⟩ := enum.surjective w; exact ⟨k,i,t,h⟩
    · rintro ⟨k,i,t,h⟩; exact ⟨enum ⟨k,i⟩,t,h⟩

theorem pair_batch (E : Finset (A × O)) (s M : ℝ) (b : ℕ) (hb : 0 < b)
    (ha : Fintype.card A ≤ b) (hs : s ≤ b) (he : (E.card : ℝ) ≤ M)
    (load : ∀ a, ((E.filter (fun e => e.1 = a)).card : ℝ) ≤ s/64) : Nonempty (Batching E b M) :=
  let ⟨T,_⟩ := pair_batch_tight E s M b hb ha hs he load; ⟨T⟩
end
end EG.Ct
