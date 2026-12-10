import Submission.OneCurve104
import Submission.CircleCollisions8

/-! Two applications of a prescribed-role support inverse yield the actual ordinary
one-supported bound, assuming the three-supported estimate. The roles and sites on
both restrictions are the original ones, not newly selected witnesses. -/
namespace Erdos104.SupportBootstrap
open Filter Finset CircleCollisions8 RealLens
abbrev Pt := ℝ × ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Array := CircleCollisions8.Marks Pt
variable {E : Type*}

/-- The exact cut in ordinary planar coordinates. -/
def On (F : Poly) (x : Pt) : Prop := MvPolynomial.eval ![x.1,x.2] F=0

def Good (D : ℕ) (F : Poly) : Prop := F ≠ 0 ∧ F.totalDegree ≤ D

def Size (M : Marks E) (n : ℕ) : Prop := ∀ i, (M.sites.image (M.p i)).card ≤ n

def All (M : Marks E) (i : Fin 3) (F : Poly) := ∀ e ∈ M.sites, On F (M.p i e)

noncomputable def mask (M : Marks E) (i : Fin 3) (F : Poly) : Finset E := by
  classical exact M.sites.filter (fun e => On F (M.p i e))

@[simp] lemma mem_mask {M : Marks E} {i : Fin 3} {F : Poly} {e : E} :
    e ∈ mask M i F ↔ e ∈ M.sites ∧ On F (M.p i e) := by classical exact mem_filter

lemma mask_subset (M : Marks E) (i : Fin 3) (F : Poly) : mask M i F ⊆ M.sites := fun _ h => (mem_mask.mp h).1

/-- Select actual sites and permute just their slot names. Restricting preserves all
size caps (also when different roles share labels). -/
def cut (M : Marks E) (S : Finset E) (h : S ⊆ M.sites) (v : Equiv.Perm (Fin 3)) : Marks E where
  sites := S
  center := M.center
  p i := M.p (v i)
  center_inj := M.center_inj.mono h
  proper _ he := (M.proper _ (h he)).comp v.injective
  unit i _ he := M.unit (v i) _ (h he)

lemma Size.cut {n : ℕ} {M : Marks E} (h : Size M n) (S : Finset E) (hh : S ⊆ M.sites) (v : Equiv.Perm (Fin 3)) : Size (cut M S hh v) n :=
  fun i => (card_le_card (image_subset_image hh)).trans (h (v i))

/-- Little-oh input from the three-genuine-supported case; the single degree bound can
be arbitrarily large, but is chosen before `n`. -/
def ThreeEstimate : Prop := ∀ D k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : Array,
  Size M n → ∀ F : Fin 3 → Poly, (∀ i, Good D (F i)) → (∀ i, All M i (F i)) → k*M.sites.card ≤ n^2

/-- Prescribed second-role density inverse with a primary already supported. The
conclusion counts distinct original marks, not just distinct selected labels. -/
def SecondInverse : Prop := ∀ D k : ℕ, ∃ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : Array,
  Size M n → ∀ F : Poly, Good D F → All M 0 F → n^2 ≤ k*M.sites.card →
    ∃ F' : Poly, Good R F' ∧ n^2 ≤ R*(mask M 1 F').card

/-- The inverse can be asked for against arrays with site type `Pt` and arbitrary
injective physical center map; there is no disjoint-labels hypothesis. -/
def OneEstimate : Prop := ∀ D k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : Array,
  Size M n → ∀ F : Poly, Good D F → All M 0 F → k*M.sites.card ≤ n^2

/-- Restrict once to B-supported marks, retain their genuine B, then switch B and C
and use the same inverse on the restricted array. The coefficient `R+1` in the
last estimate handles possible equality at both earlier density lower bounds. -/
theorem one_of_three (next : SecondInverse) (three : ThreeEstimate) : OneEstimate := by
  classical
  intro D k
  obtain ⟨r₁,h₁⟩ := next D k
  obtain ⟨r₂,h₂⟩ := next D r₁
  let D' := max D (max r₁ r₂)
  filter_upwards [h₁,h₂,three D' (r₂+1),eventually_ge_atTop 1] with n hn hm htri hn₁
  intro M hN F hF hA
  by_contra! hmany
  obtain ⟨B,hB,hb⟩ := hn M hN F hF hA hmany.le
  let σ := Equiv.swap (1:Fin 3) 2
  let T := mask M 1 B
  have hT : T ⊆ M.sites := mask_subset ..
  let U := cut M T hT σ
  have hσ₀ : σ 0=0 := by decide
  have hσ₁ : σ 1=2 := Equiv.swap_apply_left ..
  have hU : All U 0 F := by
    intro e he; change On F (M.p (σ 0) e); rw [hσ₀]; exact hA _ (hT he)
  obtain ⟨C,hC,hc⟩ := hm U (hN.cut T hT σ) F hF hU hb
  let V := mask U 1 C
  have hV : V ⊆ U.sites := mask_subset ..
  let W := cut M V (fun _ he => hT (hV he)) (.refl _)
  have hVW : W.sites = V := rfl
  have deA : D ≤ D' := le_max_left ..
  have deB : r₁ ≤ D' := le_trans (le_max_left ..) (le_max_right ..)
  have deC : r₂ ≤ D' := le_trans (le_max_right ..) (le_max_right ..)
  have dg : ∀ i : Fin 3, Good D' (![F,B,C] i) := by
    intro i; fin_cases i
    · exact ⟨hF.1,hF.2.trans deA⟩
    · exact ⟨hB.1,hB.2.trans deB⟩
    · exact ⟨hC.1,hC.2.trans deC⟩
  have law : ∀ i : Fin 3, All W i (![F,B,C] i) := by
    intro i e he; fin_cases i
    · exact hA e (hT (hV he))
    · exact (mem_mask.mp (show e ∈ mask M 1 B from hV he)).2
    · have h := (mem_mask.mp (show e ∈ mask U 1 C from he)).2
      change On C (M.p (σ 1) e) at h; rw [hσ₁] at h; exact h
  have bad := htri W (hN.cut V _ _) ![F,B,C] dg law
  rw [hVW] at bad
  change n^2 ≤ r₂ * V.card at hc
  have pos : 0 < V.card := by by_contra! z; rw [Nat.eq_zero_of_le_zero z,mul_zero] at hc; nlinarith
  rw [Nat.add_mul,one_mul] at bad
  omega

/-- Replace the previously chosen triple by witnesses exactly once, at the start;
this converts the marked estimate into the uncolored Cartesian formulation used by
finite snapshot transfer. -/
theorem bound_of_one (one : OneEstimate) (D k : ℕ) : ∀ᶠ n : ℕ in atTop, OneCurve.Bound ℝ D k n := by
  classical
  filter_upwards [one D k] with n H
  intro A B C Q hA hB hC F hf hd hw
  choose! a ha b hb c hc ab ac bc ea eb ec hF using hw
  let p : Fin 3 → Pt → Pt := ![a,b,c]
  have hi (q) (hq : q ∈ Q) : Function.Injective (p · q) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ab q hq hij) | exact False.elim (ac q hq hij) | exact False.elim (bc q hq hij) | exact False.elim (ab q hq hij.symm) | exact False.elim (ac q hq hij.symm) | exact False.elim (bc q hq hij.symm)
  let M : Array := ⟨Q,id,p,Function.injective_id.injOn,hi,fun i q hq => by
    fin_cases i
    · exact RealLens.inc_comm.mp (ea q hq)
    · exact RealLens.inc_comm.mp (eb q hq)
    · exact RealLens.inc_comm.mp (ec q hq)⟩
  have size : Size M n := by
    intro i; fin_cases i
    · exact (card_le_card (image_subset_iff.mpr ha)).trans hA
    · exact (card_le_card (image_subset_iff.mpr hb)).trans hB
    · exact (card_le_card (image_subset_iff.mpr hc)).trans hC
  exact H M size F ⟨hf,hd⟩ hF

theorem oneCurve_of_three (next : SecondInverse) (three : ThreeEstimate) (D k : ℕ) :
    ∀ᶠ n : ℕ in atTop, OneCurve.Bound ℝ D k n := bound_of_one (one_of_three next three) D k

end Erdos104.SupportBootstrap
