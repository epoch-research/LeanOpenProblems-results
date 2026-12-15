import Submission.Family
import Submission.ScanBase
/-!
Select factors in descending order. A block is selected if its *upper*
endpoint fits; thus an omitted block never affects any later decision.
-/
noncomputable section
namespace E821.Blocks
open Finset Real
open scoped ArithmeticFunction
variable {a : Frame} {b : Blocks a} {r i N M : ℕ} {A E : Finset ℕ}

lemma Fresh.restrict {P : Finset ℕ} (f : b.Fresh i A) (h : P ⊆ A) : b.Fresh i P :=
  ⟨fun x hx => f.good x (h hx), fun x hx => f.clear x (h hx)⟩

lemma Fresh.prev (f : b.Fresh (i+1) A) : b.Fresh i A :=
  ⟨f.good, fun x hx j hj => f.clear x hx j (by omega)⟩

lemma Fresh.push (f : b.Fresh (i+1) A) (hi : i < b.m) : b.Fresh i (blend A (b.W i)) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_blend hx
    exact Frame.mul_large (f.good _ hy) (b.large i hi _ hp)
  · intro x hx j hj q hq hd
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_blend hx
    have h := b.prime j (hj.trans hi) q hq
    have he := (Nat.prime_dvd_prime_iff_eq h (b.prime i hi p hp)).mp
      ((h.dvd_mul.mp hd).resolve_left (f.prev.clear _ hy j hj _ hq))
    subst q
    exact disjoint_left.mp (b.disj j i hj hi) hq hp

lemma Fresh.sum (f : b.Fresh (i+1) A) (hi : i < b.m) (g : ℕ → ℝ) :
    (∑ z ∈ blend A (b.W i), g z) = ∑ x ∈ A, ∑ p ∈ b.W i, g (x*p) :=
  sum_blend A (b.W i) (b.prime i hi) (fun x hx => f.clear x hx i (by omega)) g

lemma Scan.restrict {P : Finset ℕ} (s : b.Scan N i A E) (h : P ⊆ A) : b.Scan N i P E :=
  ⟨s.len,s.left.restrict h,s.right,fun x hx => s.lower x (h hx),
    fun x hx => s.upper x (h hx),fun x hx => s.size x (h hx)⟩

lemma Scan.take (s : b.Scan N (i+1) A E) (h : ∀ x ∈ A, x*b.B i*a.K^2000 ≤ N) :
    b.Scan N i (blend A (b.W i)) E := by
  have hi : i < b.m := s.len
  refine ⟨hi.le, s.left.push hi, s.right.prev, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_blend hx
    refine (s.lower y hy).trans ?_
    rw [prod_range_succ]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (b.lo i hi p hp))) ?_
    exact le_of_eq (by ac_rfl)
  · intro x hx
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_blend hx
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (b.hi i hi p hp))).trans (h y hy)
  · intro x hx y hy d hd
    obtain ⟨z,hz,p,hp,rfl⟩ := mem_blend hx
    exact le_trans (le_of_eq (by ac_rfl)) (s.size z hz y hy _ (blend_mem hd hp))

lemma Scan.pass (s : b.Scan N (i+1) A E) (h : ∀ x ∈ A, ¬x*b.B i*a.K^2000 ≤ N) :
    b.Scan N i A (blend E (b.W i)) := by
  have hi : i < b.m := s.len
  refine ⟨hi.le, s.left.prev, s.right.push hi, ?_, s.upper, ?_⟩
  · intro x hx
    refine (le_of_not_ge (h x hx)).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (b.cover _ hi))).trans ?_)
    rw [show a.K^10000 = a.K^8000 * a.K^2000 by rw [← pow_add]]
    exact le_of_eq (by ac_rfl)
  · intro x hx y hy d hd
    obtain ⟨z,hz,p,hp,rfl⟩ := mem_blend hy
    exact le_trans (le_of_eq (by ac_rfl)) (s.size x hx z hz _ (blend_mem hd hp))

private def total (b : Blocks a) (F : ℕ → ℝ) (i : ℕ) (A E : Finset ℕ) :=
  ∑ x ∈ A, ∑ y ∈ E, ∑ d ∈ chain b.W i, F (x*y*d)

private lemma branch_left (s : b.Scan N (i+1) A E) (F : ℕ → ℝ) :
    total b F (i+1) A E = total b F i (blend A (b.W i)) E := by
  have hi : i < b.m := s.len
  rw [total,total,s.left.sum hi]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=b.W i)]
  refine sum_congr rfl fun y _ => ?_
  rw [b.chain_sum hi,sum_comm (s:=b.W i)]
  exact sum_congr rfl fun d _ => sum_congr rfl fun p _ => by congr 1; ac_rfl

private lemma branch_right (s : b.Scan N (i+1) A E) (F : ℕ → ℝ) :
    total b F (i+1) A E = total b F i A (blend E (b.W i)) := by
  have hi : i < b.m := s.len
  rw [total,total]
  refine sum_congr rfl fun x _ => ?_
  rw [s.right.sum hi]
  refine sum_congr rfl fun y _ => ?_
  rw [b.chain_sum hi,sum_comm (s:=b.W i)]
  exact sum_congr rfl fun d _ => sum_congr rfl fun p _ => by congr 1; ac_rfl

private theorem scan_test (h : a.Tile N M) (hm : N ≤ M) (F : ℕ → ℝ) (T : ℝ) (ht : 0 ≤ T)
    (hf : ∀ A E, a.Piece N M A E → |∑ x ∈ A, ∑ y ∈ E, F (x*y)| ≤ T)
    (i : ℕ) (A E : Finset ℕ) (s : b.Scan N i A E) :
    |total b F i A E| ≤ 2^i * (a.K*T) := by
  induction i generalizing A E with
  | zero => simpa only [total,chain,sum_singleton,mul_one,pow_zero,one_mul] using scan_base h hm F T ht hf A E s
  | succ i ih =>
    let fits := fun x : ℕ => x*b.B i*a.K^2000 ≤ N
    have h1 := s.restrict (filter_subset fits A)
    have h2 := s.restrict (filter_subset (fun x => ¬ fits x) A)
    have he : total b F (i+1) A E = total b F (i+1) (A.filter fits) E +
        total b F (i+1) (A.filter fun x => ¬ fits x) E :=
      (sum_filter_add_sum_filter_not A fits _).symm
    rw [he, branch_left h1, branch_right h2, pow_succ' (2:ℝ) i, mul_assoc (2:ℝ), two_mul]
    refine (abs_add_le ..).trans (add_le_add (ih _ _ (h1.take ?_)) (ih _ _ (h2.pass ?_)))
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun x hx => (mem_filter.mp hx).2

theorem Ready.arrange (hr : b.Ready r) : a.Arrange b.family := by
  intro N M h hm F T ht hf
  have he := scan_test h hm F T ht hf _ _ _ (hr.start h hm)
  simp only [total,sum_singleton,one_mul] at he
  refine he.trans ?_
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.count) (by positivity)) ht

theorem Ready.estimate (h : b.Ready r) (hr : 1 ≤ r) (hk : a.K^(40*r) ≤ a.X)
    (hl : (a.X:ℝ)/a.K^2 ≤ ∑ n ∈ a.patch, Λ n) :
    a.X^(r-1) ≤ (Good r a.X).card ^ r :=
  a.finish b.family r hr hk h.stock h.arrange (h.smooth hr) h.harm hl
end E821.Blocks
