import Submission.RealLens104

/-! # Transferring a finite static twin estimate to the real ultrapower -/
namespace Erdos104.TwinTransfer
open RealLens Filter Finset
noncomputable section
variable {K : Type*} [Field K]

/-- A proper static mark with one opposite companion depending only on its hub `c`. -/
def Witness (A B C : Finset (Pt K)) (d : Pt K → Pt K) (q : Pt K) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d c ≠ c ∧ Inc a q ∧ Inc b q ∧ Inc q c ∧ Inc (flip a b q) (d c)

/-- A cardinal estimate for distinct proper static marks: both primary roles and the set of hubs
have at most `n` labels. There is no injectivity assumption on the chosen twins. -/
def Bound (K : Type*) [Field K] (k n : ℕ) : Prop :=
  ∀ (A B C Q : Finset (Pt K)), A.card ≤ n → B.card ≤ n → C.card ≤ n →
    ∀ d : Pt K → Pt K, (∀ q ∈ Q, Witness A B C d q) → k*Q.card ≤ n^2

def RealStatic : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, Bound ℝ k n

private def repr (x : Hyperreal) : ℕ → ℝ := (Hyperreal.ofSeq_surjective x).choose
private theorem of_repr (x : Hyperreal) : Hyperreal.ofSeq (repr x) = x :=
  (Hyperreal.ofSeq_surjective x).choose_spec
private def ev (n : ℕ) (x : Pt Hyperreal) : Pt ℝ := (repr x.1 n, repr x.2 n)
private def cls : (ℕ → ℝ) →+* Hyperreal where
  toFun := Hyperreal.ofSeq
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
private theorem cls_repr (x : Hyperreal) : cls (repr x) = x := of_repr x

private theorem ev_injective_pair {x y : Pt Hyperreal} :
    ∀ᶠ n in hyperfilter ℕ, ev n x = ev n y → x = y := by
  by_cases h : x = y
  · exact .of_forall fun _ _ => h
  · apply (Ultrafilter.eventually_not (p := fun n => ev n x = ev n y)).mpr
      (show ¬ ∀ᶠ n in hyperfilter ℕ, ev n x = ev n y by
        intro he
        have e (a b : Hyperreal) (h : ∀ᶠ n in hyperfilter ℕ, repr a n = repr b n) : a = b :=
          (of_repr a).symm.trans ((Filter.Germ.coe_eq.mpr h).trans (of_repr b))
        exact h (Prod.ext (e _ _ (he.mono fun _ hh => congrArg Prod.fst hh))
          (e _ _ (he.mono fun _ hh => congrArg Prod.snd hh)))) |>.mono
    exact fun _ hh he => False.elim (hh he)

private theorem ev_inc {x y : Pt Hyperreal} (h : Inc x y) :
    ∀ᶠ n in hyperfilter ℕ, Inc (ev n x) (ev n y) := by
  have e : cls ((repr x.1-repr y.1)^2+(repr x.2-repr y.2)^2) = cls 1 := by
    simpa only [map_add,map_pow,map_sub,map_one,cls_repr] using! h
  exact Filter.Germ.coe_eq.mp e

private theorem ev_flip_inc {x y z w : Pt Hyperreal} (h : Inc (flip x y z) w) :
    ∀ᶠ n in hyperfilter ℕ, Inc (flip (ev n x) (ev n y) (ev n z)) (ev n w) := by
  have e : cls ((repr x.1+repr y.1-repr z.1-repr w.1)^2+
                (repr x.2+repr y.2-repr z.2-repr w.2)^2) = cls 1 := by
    simpa only [map_add,map_pow,map_sub,map_one,cls_repr] using! h
  exact Filter.Germ.coe_eq.mp e

/-- One simultaneous ordinary real snapshot of a finite hyperreal diagram of true primary
pairs and their opposite lenses. No standard-part map, order transfer, or real closedness needed. -/
theorem snapshot (W : Finset (Pt Hyperreal)) : ∃ f : Pt Hyperreal → Pt ℝ,
    Set.InjOn f W ∧ (∀ a ∈ W, ∀ q ∈ W, Inc a q → Inc (f a) (f q)) ∧
    (∀ a ∈ W, ∀ b ∈ W, ∀ q ∈ W, ∀ c ∈ W, Inc (flip a b q) c → Inc (flip (f a) (f b) (f q)) (f c)) := by
  have h₁ : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ W, ∀ b ∈ W, ev n a = ev n b → a = b :=
    W.eventually_all.mpr fun _ _ => W.eventually_all.mpr fun _ _ => ev_injective_pair
  have h₂ : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ W, ∀ q ∈ W, Inc a q → Inc (ev n a) (ev n q) := by
    refine W.eventually_all.mpr fun a _ => W.eventually_all.mpr fun q _ => ?_
    by_cases h : Inc a q
    · exact (ev_inc h).mono fun _ h' _ => h'
    · exact .of_forall fun _ h' => (h h').elim
  have h₃ : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ W, ∀ b ∈ W, ∀ q ∈ W, ∀ c ∈ W,
      Inc (flip a b q) c → Inc (flip (ev n a) (ev n b) (ev n q)) (ev n c) := by
    refine W.eventually_all.mpr fun a _ => W.eventually_all.mpr fun b _ => W.eventually_all.mpr fun q _ =>
      W.eventually_all.mpr fun c _ => ?_
    by_cases h : Inc (flip a b q) c
    · exact (ev_flip_inc h).mono fun _ hh _ => hh
    · exact .of_forall fun _ h' => (h h').elim
  obtain ⟨n,hI,hL,hT⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨ev n,fun a ha b hb => hI a ha b hb,hL,hT⟩

/-- Exact transfer of any one numerical real bound (no uniformity assumptions). -/
theorem Bound.hyperreal {k n : ℕ} (H : Bound ℝ k n) : Bound Hyperreal k n := by
  classical
  intro A B C Q hA hB hC d hQ
  let W := A ∪ B ∪ C ∪ Q ∪ C.image d
  have hAW : A ⊆ W := by intro x hx; simp [W,hx]
  have hBW : B ⊆ W := by intro x hx; simp [W,hx]
  have hCW : C ⊆ W := by intro x hx; simp [W,hx]
  have hQW : Q ⊆ W := by intro x hx; simp [W,hx]
  have hdW {c} (hc : c ∈ C) : d c ∈ W := mem_union_right _ (mem_image_of_mem d hc)
  obtain ⟨f,hi,hinc,hflip⟩ := snapshot W
  let e := fun c : C => f c
  have hei : Function.Injective e := fun a b hab => Subtype.ext (hi (hCW a.2) (hCW b.2) hab)
  let g := Function.extend e (fun c : C => f (d c)) 0
  have hg (c : Pt Hyperreal) (hc : c ∈ C) : g (f c) = f (d c) := hei.extend_apply _ _ ⟨c,hc⟩
  have hQi : (Q.image f).card = Q.card := card_image_of_injOn (hi.mono hQW)
  rw [←hQi]
  apply H (A.image f) (B.image f) (C.image f) (Q.image f) (card_image_le.trans hA)
    (card_image_le.trans hB) (card_image_le.trans hC) g
  intro z hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hd,haq,hbq,hqc,hr⟩ := hQ q hq
  refine ⟨f a,mem_image_of_mem f ha,f b,mem_image_of_mem f hb,f c,mem_image_of_mem f hc,
    fun h => hab (hi (hAW ha) (hBW hb) h),fun h => hac (hi (hAW ha) (hCW hc) h),
    fun h => hbc (hi (hBW hb) (hCW hc) h),?_,hinc _ (hAW ha) _ (hQW hq) haq,
    hinc _ (hBW hb) _ (hQW hq) hbq, hinc _ (hQW hq) _ (hCW hc) hqc,?_⟩
  · rw [hg _ hc]; exact fun h => hd (hi (hdW hc) (hCW hc) h)
  · rw [hg _ hc]; exact hflip _ (hAW ha) _ (hBW hb) _ (hQW hq) _ (hdW hc) hr

end
end Erdos104.TwinTransfer
