import Submission.Proof.WindowMovieReels

/-! Charge a rejected name/subwindow by a witnessed exceptional complex base.
A short subwindow contains at most `W` marks in a fixed physical graph role
with that name, even when either coordinate separately is noninjective. -/
namespace Research104.WindowMovie
noncomputable section
open Finset FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000
variable {A J M : Type*} [Fintype A] [Fintype J] [Fintype M]

structure Cast (assign : M → J) (lab : Fin 2 → M → A) (act : Bool → J → Finset A) (cut : ℕ) where
  saved : Finset M
  side : saved → Bool
  active : ∀ z r,lab r z.val∈act (side z) (assign z.val)
  cost : Fintype.card M ≤ saved.card+cut

abbrev markBase (P : Paths J) (assign : M → J) (time : M → ℝ) (m : M) := P.x (assign m) (P.atT (assign m) (time m))

theorem casting (P : Paths J) (assign : M → J) (time : M → ℝ) (lab : Fin 2 → M → A) (ord : M → ℂ)
    (listed : ∀ z,time z∈P.marks (assign z)) (f : A → Graph) {H : A×A → Finset ℂ} {d L D : ℕ} (R : Reels P f H d L D)
    (read : ∀ r z,(f (lab r z)).den.eval (markBase P assign time z)≠0 → (f (lab r z)).val (markBase P assign time z)=ord z)
    (uniq : ∀ r z w,lab r z=lab r w → assign z=assign w → time z=time w → z=w) {W : ℕ} (width : ∀ j,(P.marks j).card≤W) :
    Nonempty (Cast assign lab R.act (2*W*Fintype.card A*(2*d*(L+L*D)+D))) := by
  let bad (r : Fin 2) := univ.filter (fun z ↦ ∃ s,P.x (assign z) s∈R.E (lab r z))
  let js (a : A) := univ.filter (fun j ↦ ∃ s,P.x j s∈R.E a)
  have cap (a : A) : (js a).card≤(R.E a).card := by
    choose s hs using fun j : js a ↦ (mem_filter.mp j.property).2
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun j : js a ↦ (⟨P.x j.val (s j),hs j⟩ : R.E a))
      (fun u v e ↦ Subtype.ext (congrArg Sigma.fst (@P.inj ⟨u.val,s u⟩ ⟨v.val,s v⟩ (show P.x u.val (s u)=P.x v.val (s v) from congrArg Subtype.val e))))
  let bank := univ.sigma js
  have account : bank.card≤Fintype.card A*(2*d*(L+L*D)+D) := by
    rw [show bank=univ.sigma js from rfl,card_sigma]; exact (sum_le_card_nsmul _ _ _ fun a _ ↦ (cap a).trans (R.price a)).trans_eq (by simp)
  have bill (r) : (bad r).card≤W*(Fintype.card A*(2*d*(L+L*D)+D)) := by
    let key (z : M) : Σ _ : A,J := ⟨lab r z,assign z⟩
    apply (card_le_mul_card_image_of_maps_to (f := key) (t := bank) (fun z hz ↦ mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩⟩) W ?_).trans (Nat.mul_le_mul_left W account)
    rintro ⟨a,j⟩ _; apply (card_le_card_of_injOn time ?_ ?_).trans (width j)
    · intro z hz; have e : assign z=j := congrArg (fun k : Σ _ : A,J ↦ k.2) (mem_filter.mp hz).2; exact e ▸ listed z
    · intro z hz w hw eq; have e := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm; exact uniq r z w (congrArg Sigma.fst e) (congrArg (fun k : Σ _ : A,J ↦ k.2) e) eq
  let S := univ \ (bad 0 ∪ bad 1)
  have ok (z : S) (r : Fin 2) (s) : P.x (assign z.val) s∉R.E (lab r z.val) := by
    intro e; apply (mem_sdiff.mp z.property).2; fin_cases r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,_,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,e⟩)
  have h (z : S) := R.cover (assign z.val) (lab 0 z.val) (lab 1 z.val) (P.atT _ (time z.val)) (ok z 0) (ok z 1)
    ((read 0 _ (R.regular _ _ (ok z 0) _)).trans (read 1 _ (R.regular _ _ (ok z 1) _)).symm)
  choose side h0 h1 using h
  refine ⟨⟨S,side,(fun z r ↦ by fin_cases r; exact h0 z; exact h1 z),?_⟩⟩
  have eq := card_sdiff_add_card_eq_card (subset_univ (bad 0 ∪ bad 1)); rw [card_univ] at eq
  change S.card+_=Fintype.card M at eq; nlinarith only [eq,card_union_le (bad 0) (bad 1),bill 0,bill 1]
end
end Research104.WindowMovie
