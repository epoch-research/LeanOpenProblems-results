import Submission.Proof.HeightCalibrateFrame
import Submission.Proof.HeightCalibrateFinish

/-! Completion by bars (not the erased side measurements). Two distinct *sites*
are needed to read an owner or a last primary. -/
namespace HeightCalibrate
open Finset Slots Reading MixedMinor
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] {T : Slots I E} {S : Finset E} {d t s : ℕ}

theorem marks_used {e : E} (he : e ∈ S) (i : Fin 3) : marks T e i ∈ used T S := by
  have h := members (T := T) he; fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2

theorem other_used {v : I} {e : E} (he : e ∈ S) : T.other v e ∈ used T S := by
  have h := members (T := T) he; dsimp [other]; split <;> tauto

theorem other_ne_owner (v : I) (e : E) : T.p e ≠ T.other v e := by
  dsimp [other]; split
  · exact fun h => disjoint_left.mp T.hr (T.p_mem e) (h ▸ T.r_mem e)
  · exact fun h => disjoint_left.mp T.hl (T.p_mem e) (h ▸ T.q_mem e)

theorem other_norm (p : I → Pt F) {A : Finset E} {v : I} {e : E} (he : e ∈ T.star A v) :
    D (p v) (p (T.other v e)) = D (p (T.q e)) (p (T.r e)) := by
  obtain eq|eq := (mem_filter.mp he).2
  · simp [other,eq]
  · have ne : T.q e ≠ v := eq ▸ T.qr_ne e; simp [other,ne,eq,D_symm]

/-- The `40^5` is five two-range layers. Neither remaining degree nor the
number of lost measurements occurs in the exponent. -/
theorem complete_bars (P : T.Parent S d t s) (X K : Finset I) (l : ℕ)
    (rest : (P.V X \ K).card ≤ l) (busy : 2*l+2*X.card+1 ≤ s) (minD : l+2*X.card+2 ≤ d)
    (p : I → Pt F) (z : E → Pt F) (H : HeightLaw F) (B : ℕ) (known : ∀ i ∈ K, Cap H B (p i))
    (sep : ∀ i ∈ used T (P.C X), ∀ j ∈ used T (P.C X), i ≠ j → D (p i) (p j) ≠ 0)
    (sepS : ∀ e ∈ P.C X, ∀ f ∈ P.C X, e ≠ f → D (z e) (z f) ≠ 0)
    (unit : ∀ e ∈ P.C X, ∀ i, D (p (marks T e i)) (z e) = 1) :
    (∀ i ∈ used T (P.C X), Cap H (40^5*B) (p i)) ∧ ∀ e ∈ P.C X, Cap H (40^5*B) (z e) := by
  let A := P.C X
  have capZ {e : E} (he : e ∈ A) (a b : Fin 3) (ne : marks T e b ≠ marks T e a) {k : ℕ}
      (ha : Cap H k (p (marks T e a))) (hb : Cap H k (p (marks T e b))) : Cap H (40*k) (z e) := by
    apply twoRange H (sep _ (marks_used he _) _ (marks_used he _) ne) ha hb <;>
      (rw [D_symm,unit _ he,H.one]; exact Nat.zero_le _)
  have owners {v : I} (hv : v ∈ A.image T.p) : Cap H (40^2*B) (p v) := by
    obtain ⟨e,he,f,hf,ne⟩ := P.owner_pair rest busy hv
    have site {i : E} (hi : i ∈ fib (T.inner A K) T.p v) : i ∈ A ∧ T.p i = v ∧ Cap H (40*B) (z i) := by
      obtain ⟨hi,eq⟩ := mem_filter.mp hi; obtain ⟨ha,hq,hr⟩ := mem_filter.mp hi
      exact ⟨ha,eq,capZ ha 0 1 (T.qr_ne i).symm (known _ hq) (known _ hr)⟩
    obtain ⟨eA,eq,ce⟩ := site he; obtain ⟨fA,fq,cf⟩ := site hf
    have z1 : D (p v) (z e) = 1 := eq ▸ unit e eA 2
    have z2 : D (p v) (z f) = 1 := fq ▸ unit f fA 2
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using twoRange H (sepS _ fA _ eA ne.symm) ce cf
      (by rw [z1,H.one]; omega) (by rw [z2,H.one]; omega)
  have pri {v : I} (hv : v ∈ P.V X) : Cap H (40^4*B) (p v) := by
    obtain ⟨e,he,f,hf,ef⟩ := P.primary_pair rest minD hv
    have atSite {i : E} (hi : i ∈ (T.star A v).filter (T.other v · ∈ K)) :
        i ∈ A ∧ D (p v) (z i) = 1 ∧ Cap H (40^3*B) (z i) := by
      obtain ⟨hi,hk⟩ := mem_filter.mp hi; obtain ⟨ha,hv'⟩ := mem_filter.mp hi
      have own := owners (mem_image_of_mem _ ha); have kn := (known _ hk).mono (by omega : B ≤ 40^2*B)
      have two (j : Fin 3) (eq : T.other v i = marks T i j) : Cap H (40^3*B) (z i) := by
        have ne := other_ne_owner (T := T) v i; rw [eq] at ne kn
        simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using capZ ha j 2 ne kn own
      rcases hv' with eq|eq
      · exact ⟨ha,eq ▸ unit i ha 0,two 1 (by simp [other,eq,marks])⟩
      · have ne : T.q i ≠ v := eq ▸ T.qr_ne i
        exact ⟨ha,eq ▸ unit i ha 1,two 0 (by simp [other,ne,marks])⟩
    obtain ⟨ha,eq,ce⟩ := atSite he; obtain ⟨hb,fq,cf⟩ := atSite hf
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using twoRange H (sepS _ hb _ ha ef.symm) ce cf (by rw [eq,H.one]; omega) (by rw [fq,H.one]; omega)
  constructor
  · intro i hi; simp only [used,mem_union,mem_image] at hi
    rcases hi with (⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
    · exact (owners (mem_image_of_mem _ he)).mono (by omega)
    · exact (pri (P.inside he).1).mono (by omega)
    · exact (pri (P.inside he).2).mono (by omega)
  · intro e he; simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using capZ he 0 1 (T.qr_ne e).symm (pri (P.inside he).1) (pri (P.inside he).2)
end
end HeightCalibrate
