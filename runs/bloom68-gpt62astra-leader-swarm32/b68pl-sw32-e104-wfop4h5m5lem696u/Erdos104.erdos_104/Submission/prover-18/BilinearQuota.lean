import Submission.BilinearGerms
import Submission.FrameSpecialize

/-! Uniform ordinary double-hit bounds apply to admitted germ records without loss of
true marks, for any one of the three possible globally supported pairs of roles. -/

noncomputable section
namespace Erdos104.BilinearGerms
open Filter TwoFrames ComplexConjugate Finset
open scoped Matrix
universe v
variable {I J : Type*} (U : Ultrafilter I) (V : Ultrafilter J)

private def reversal {A : Type*} (d : Fin 4→A) := ![d 3,d 1,d 2,d 0]

private theorem second_reverse {A : Type*} (d : Fin 4→A) : reversal (reversal d) = d := by
  funext i; fin_cases i <;> rfl

private theorem quad_reversal {R : Type*} [Field R] (s : R→R) (d : Fin 4→R) (z : R) :
    PairedFront.quad (reversal d) z (s z) = form s d z := by
  change d 3 * z * s z + d 1 * z + d 2 * s z + d 0 = d 0 + d 1*z + d 2*s z+d 3*z*s z
  ring

private theorem norm_of_unit {z q : ℂ} (h : (z-q)*(conj z-conj q)=1) : dist z q = 1 := by
  rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  have HH : ‖z-q‖^2=(1:ℝ) := by exact_mod_cast h
  rw [Complex.dist_eq]; nlinarith [norm_nonneg (z-q)]

/-- The ordered-pair version, when roles 0 and 1 lie on one nonzero field form. -/
theorem ordered_quota {m N n : ℕ} (law : PairFrame.Law.{0,v} m N) (hn : N≤n)
    {M : Type v} [Fintype M] (P : Finset (E U V)) (hP : P.card≤n)
    (a b t q : M→E U V) (hq : Function.Injective q) (hmem : ∀ e, a e∈P ∧ b e∈P ∧ t e∈P)
    (hne : ∀e, a e≠b e ∧ a e≠t e ∧ b e≠t e)
    (unit : ∀e, ∀z∈[a e,b e,t e], (z-q e)*(bar U V z-bar U V (q e))=1)
    (c : Fin 4→E U V) (hc : c≠0)
    (g : ∀e, form (bar U V) c (a e)=0 ∧ form (bar U V) c (b e)=0) : m*Fintype.card M<n^2 := by
  classical
  let D := P ∪ univ.image q
  let z : Fin 3 → M → E U V := ![a,b,t]
  obtain ⟨T,hinj,hcoeff,hu,hs⟩ := frame U V D z q c
  have inz (x) (h : x∈P) : x∈D := subset_union_left h
  have inq (e : M) : q e ∈ D := subset_union_right (mem_image_of_mem q (mem_univ e))
  have reg (x y) (hx : x∈P) (hy : y∈P) (h : x≠y) : T x ≠ T y :=
    fun e ↦ h (hinj (inz _ hx) (inz _ hy) e)
  let d := T∘c
  have hd : d≠0 := fun he ↦ hc (funext fun i ↦ (hcoeff i).mp (congrFun he i))
  have rz : reversal (0 : Fin 4 → ℂ)=0 := by funext i; fin_cases i <;> rfl
  have hdr : reversal d≠0 := fun he ↦ hd ((second_reverse d).symm.trans ((congrArg reversal he).trans rz))
  have hit (e : M) (i : Fin 3) : dist (T (z i e)) (T (q e))=1 := by
    apply norm_of_unit ((hu i e).mpr (unit e _ ?_)); fin_cases i <;> simp [z]
  refine FrameSpecialize.complex_sites law hn (P.image T) (card_image_le.trans hP) (T∘a) (T∘b) (T∘t) (T∘q)
    (fun e f he ↦ hq (hinj (inq e) (inq f) he)) ?_ ?_ (fun e ↦ ⟨hit e 0, hit e 1, hit e 2⟩)
    (reversal d) hdr (fun e ↦ ?_)
  · intro e; exact ⟨mem_image_of_mem T (hmem e).1,mem_image_of_mem T (hmem e).2.1,mem_image_of_mem T (hmem e).2.2⟩
  · intro e; obtain ⟨ha,hb,ht⟩ := hmem e; obtain ⟨ab,at',bt⟩ := hne e
    exact ⟨reg _ _ ha hb ab,reg _ _ ha ht at',reg _ _ hb ht bt⟩
  · rw [quad_reversal conj,quad_reversal conj]
    exact ⟨(hs 0 e).mpr (g e).1,(hs 1 e).mpr (g e).2⟩

/-- The actual output predicates of the finite menu splitter; here the involution is
suppressed since it is the literal nested conjugation. -/
def pairOn {X : Type*} (W : Finset X) (c : Fin 4→E U V) (a b : X→E U V) : Prop :=
  ∀e∈W, form (bar U V) c (a e)=0 ∧ form (bar U V) c (b e)=0

def supported {X : Type*} (W : Finset X) (a b t : X→E U V) : Prop :=
  ∃ d : Fin 4→E U V, d≠0 ∧ (pairOn U V W d a b ∨ pairOn U V W d a t ∨ pairOn U V W d b t)

/-- Quota directly on the original selected subset `W`. Any ONE supported pair among
AB,AC,BC works, and sites can coincide across different marks. -/
theorem supported_quota {m N n : ℕ} (law : PairFrame.Law.{0,v} m N) (hn : N≤n)
    {X : Type v} (W : Finset X) (P : Finset (E U V)) (hP : P.card≤n) (a b t q : X→E U V)
    (hq : Set.InjOn q W) (hmem : ∀e∈W, a e∈P ∧ b e∈P ∧ t e∈P)
    (hne : ∀e∈W, a e≠b e ∧ a e≠t e ∧ b e≠t e)
    (unit : ∀e∈W, ∀z∈[a e,b e,t e], (z-q e)*(bar U V z-bar U V (q e))=1)
    (S : supported U V W a b t) : m*W.card < n^2 := by
  let A : W → E U V := fun e ↦ a e
  let B : W → E U V := fun e ↦ b e
  let C : W → E U V := fun e ↦ t e
  let Q : W → E U V := fun e ↦ q e
  have iq : Function.Injective Q := fun x y he ↦ Subtype.ext (hq x.2 y.2 he)
  obtain ⟨c,hc,hab|hac|hbc⟩ := S
  · simpa only [Fintype.card_coe] using ordered_quota U V law hn P hP A B C Q iq
      (fun e ↦ hmem e e.2) (fun e ↦ hne e e.2) (fun e ↦ unit e e.2) c hc (fun e ↦ hab e e.2)
  · simpa only [Fintype.card_coe] using ordered_quota U V law hn P hP A C B Q iq
      (fun e ↦ ⟨(hmem e e.2).1,(hmem e e.2).2.2,(hmem e e.2).2.1⟩)
      (fun e ↦ ⟨(hne e e.2).2.1,(hne e e.2).1,(hne e e.2).2.2.symm⟩)
      (fun e z hz ↦ unit e e.2 z (by simpa [A,B,C,or_comm,or_left_comm,or_assoc] using hz)) c hc (fun e ↦ hac e e.2)
  · simpa only [Fintype.card_coe] using ordered_quota U V law hn P hP B C A Q iq
      (fun e ↦ ⟨(hmem e e.2).2.1,(hmem e e.2).2.2,(hmem e e.2).1⟩)
      (fun e ↦ ⟨(hne e e.2).2.2,(hne e e.2).1.symm,(hne e e.2).2.1.symm⟩)
      (fun e z hz ↦ unit e e.2 z (by simpa [A,B,C,or_comm,or_left_comm,or_assoc] using hz)) c hc (fun e ↦ hbc e e.2)

/-- Width-scaled threshold version. In particular three rosters of size at most `n` can
be used via their union (take `C=3`), even when `W` is a thin subset of the originals. -/
theorem no_large (cap : ∀ m, ∃ N, PairFrame.Law.{0,v} m N) (C D : ℕ) :
    ∃ N, ∀ {n}, N≤n → ∀ {X : Type v} (W : Finset X) (P : Finset (E U V)), P.card≤C*n →
    ∀ (a b t q : X→E U V), Set.InjOn q W → (∀e∈W, a e∈P ∧ b e∈P ∧ t e∈P) →
    (∀e∈W, a e≠b e ∧ a e≠t e ∧ b e≠t e) →
    (∀e∈W, ∀z∈[a e,b e,t e], (z-q e)*(bar U V z-bar U V (q e))=1) →
    n^2≤D*W.card → ¬ supported U V W a b t := by
  obtain ⟨N,hN⟩ := cap ((C+1)^2*D)
  refine ⟨N,?_⟩
  intro n hn X W P hP a b t q iq hm ne unit hd hs
  have hu := supported_quota U V hN (hn.trans (Nat.le_mul_of_pos_left n (Nat.zero_lt_succ C))) W P
    (hP.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) a b t q iq hm ne unit hs
  rw [mul_pow, Nat.mul_assoc] at hu
  exact (Nat.not_le_of_gt hu) (Nat.mul_le_mul_left ((C+1)^2) hd)

end Erdos104.BilinearGerms
