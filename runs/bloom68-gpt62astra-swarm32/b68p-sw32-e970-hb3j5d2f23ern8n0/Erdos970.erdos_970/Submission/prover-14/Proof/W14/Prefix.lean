import Submission.Proof.W31.Paths
/-! # Integer product fibres below a passed two-prime prefix -/
namespace Pass31.Macro14
noncomputable section
open Finset Real

/-- The distinct products of the target positive passed nodes. -/
def D (s : State) (t : ℝ) : Finset ℕ := (s.targetPaths t).image List.prod
/-- Per-node weight, indexed by the actual integer modulus. -/
def W (s : State) (d : ℕ) : ℝ := (s.E / d) / log (s.E / d)^2
/-- The first two axes in decreasing prime order. The sentinel is 1, not a prime. -/
def fst (d : ℕ) : ℕ := d.primeFactorsList.reverse.headD 1
def snd (d : ℕ) : ℕ := d.primeFactorsList.reverse.tail.headD 1

theorem D_spec {s : State} {t : ℝ} {d : ℕ} : d ∈ D s t ↔
    d ≠ 0 ∧ d.primeFactorsList.reverse ∈ s.targetPaths t := by
  constructor
  · rintro hd; obtain ⟨ps,hps,rfl⟩ := mem_image.mp hd
    have h := (mem_targetPaths.mp hps).1
    exact ⟨h.prod_pos.ne', h.eq_reverse_primeFactorsList ▸ hps⟩
  · rintro ⟨hd,h⟩
    exact mem_image.mpr ⟨_,h,by simp [Nat.prod_primeFactorsList hd]⟩

theorem sum_D {M : Type*} [AddCommMonoid M] (s : State) (t : ℝ) (f : ℕ → M) :
    ∑ d ∈ D s t, f d = ∑ ps ∈ s.targetPaths t, f ps.prod := by
  exact sum_image fun _ h _ h' he => (mem_targetPaths.mp h).1.eq_of_prod_eq (mem_targetPaths.mp h').1 he

theorem sum_W_D (s : State) (t : ℝ) : ∑ d ∈ D s t, W s d = F t s := by
  simp only [sum_D, W, F, State.ell, endState_E]

theorem W_nonneg {s : State} (h : 0 ≤ s.E) (d : ℕ) : 0 ≤ W s d := by unfold W; positivity

theorem D_pos_le {s : State} (hs : 1 ≤ s.E) {d : ℕ} {t : ℝ} (hd : d ∈ D s t) :
    0 < d ∧ (d : ℝ) ≤ s.E := by
  obtain ⟨ps,hps,rfl⟩ := mem_image.mp hd
  exact ⟨(mem_targetPaths.mp hps).1.prod_pos, (mem_targetPaths.mp hps).1.prod_le hs⟩

private theorem pair_iff (ps : List ℕ) {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1) :
    (ps.headD 1 = p ∧ ps.tail.headD 1 = q) ↔ ∃ qs, ps = p::q::qs := by
  cases ps with
  | nil => simp [Ne.symm hp]
  | cons r rs => cases rs with
    | nil => simp [Ne.symm hq]
    | cons u us => simp

/-- The mass in this *single ordered prefix* is exactly the ordinary passed count at its residual
state.  Distinct suffix lists and distinct integer products are both handled without multiplicity. -/
theorem sum_W_pair {s : State} {p q : ℕ} (hp : p ∈ s.kids) (hq : q ∈ (s.child p).kids) (t : ℝ) :
    ∑ d ∈ (D s t).filter (fun d => fst d = p ∧ snd d = q), W s d =
      F t ((s.child p).child q) := by
  classical
  have hp₁ := (mem_kids.mp hp).2.1.ne_one
  have hq₁ := (mem_kids.mp hq).2.1.ne_one
  rw [sum_filter, sum_D]
  let S := (s.targetPaths t).filter (fun ps => ps.headD 1 = p ∧ ps.tail.headD 1 = q)
  have h1 : (∑ ps ∈ s.targetPaths t, if fst ps.prod = p ∧ snd ps.prod = q then W s ps.prod else 0) =
      ∑ ps ∈ S, W s ps.prod := by
    dsimp [S]; rw [sum_filter]
    apply sum_congr rfl
    intro ps hps
    simp only [fst,snd, ← (mem_targetPaths.mp hps).1.eq_reverse_primeFactorsList]
  rw [h1]
  have h2 : S = (((s.child p).child q).targetPaths t).image (fun qs => p::q::qs) := by
    ext ps
    simp only [S, mem_filter, pair_iff ps hp₁ hq₁, mem_image]
    constructor
    · rintro ⟨hps,qs,rfl⟩
      exact ⟨qs,(cons_mem_targetPaths.mp (cons_mem_targetPaths.mp hps).2).2,rfl⟩
    · rintro ⟨qs,hqs,rfl⟩
      exact ⟨cons_mem_targetPaths.mpr ⟨hp,cons_mem_targetPaths.mpr ⟨hq,hqs⟩⟩,qs,rfl⟩
  rw [h2, sum_image]
  · dsimp only [F]; apply sum_congr rfl; intro qs _
    dsimp only [W, State.ell]; rw [endState_E]; simp [div_div, mul_assoc]
  · intro u _ v _ eq
    exact (List.cons.inj (List.cons.inj eq).2).2

/-- Either prefix axis is an actual divisor whenever it is a prime (otherwise it is the sentinel). -/
theorem pair_factors (d : ℕ) : fst d ∣ d ∧ snd d ∣ d := by
  have memd : ∀ p ∈ d.primeFactorsList.reverse, p ∣ d := fun p hp => Nat.dvd_of_mem_primeFactorsList (List.mem_reverse.mp hp)
  unfold fst snd
  generalize d.primeFactorsList.reverse = ps at *
  cases ps with
  | nil => simp
  | cons p ps => cases ps with
    | nil => simpa using memd p (by simp)
    | cons q qs => exact ⟨memd p (by simp),memd q (by simp)⟩

end
end Pass31.Macro14
