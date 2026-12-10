import Submission.RemoteGeomBase

/-! Local bounds have frozen labels. An actual label is never assumed independent
of a physical digit. Charge all labels only where they cannot be read instead. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout

open Classical in
def single (A : Layout) (f i : ℕ) := (range (A.M f)).filter (A.allowed f i)

structure LocalBounds (A : Layout) (U V B : ℕ → ℕ) : Prop where
  one : ∀ f i, i < A.K f → (single A f i).card ≤ U f
  two : ∀ f i j d c, i < A.K f → j < A.K f → c ≤ 1 → (A.fiber f i j d c).card ≤ V f
  code : ∀ f i j d c k, i < A.K f → j < A.K f → c ≤ 1 →
    ((A.fiber f i j d c).filter fun z => A.code f i z.1=k).card ≤ B f

abbrev oneCost (A : Layout) (U : ℕ → ℕ) (f : ℕ) := A.K f * U f
abbrev twoCost (A : Layout) (V : ℕ → ℕ) (f : ℕ) := (A.K f)^2 * V f

def allTags {α : Type*} [DecidableEq α] (A : Layout) (f : ℕ) (F : ℕ → Finset α) :=
  (range (A.K f)).biUnion F

lemma allTags_le {α : Type*} [DecidableEq α] {A : Layout} {f b : ℕ} (F : ℕ → Finset α)
    (h : ∀ i, i < A.K f → (F i).card ≤ b) : (allTags A f F).card ≤ A.K f * b := by
  apply card_biUnion_le.trans
  exact ((range (A.K f)).sum_le_card_nsmul _ _ (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp)

lemma mem_allTags {α : Type*} [DecidableEq α] {A : Layout} {f i : ℕ} {F : ℕ → Finset α} {x : α}
    (hi : i < A.K f) (hx : x ∈ F i) : x ∈ allTags A f F := mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩

variable {A : Layout} {U V B : ℕ → ℕ} {X : Finset Pair} {s t n f : ℕ}

lemma branch_free : Branch A X f (A.M f) := fun _ _ =>
  ⟨range _,(card_range _).le,fun _ _ _ => mem_range.mpr (Nat.mod_lt _ (A.hM _))⟩

lemma branch_old (h : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (hf : A.Active s f) :
    Branch A X f (oneCost A U f) := by
  classical
  intro z hz; refine ⟨allTags A f (single A f),allTags_le _ (h.one f),?_⟩
  intro w hw _
  exact mem_allTags (Nat.mod_lt _ (A.hK f)) (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (A.hM f)),
    (A.mem_edges.mp (he hw)).2.2.2.1 _ hf.1 hf.2⟩)

/-- `rows` may discard solutions (e.g. by a first-code test), but must cover the
actually reached digit pair at the actual labels, target, and entry carry. -/
lemma branch_tags (he : Sums X n) (rows : ℕ → ℕ → ℕ → Finset Pair) (b : ℕ)
    (hc : ∀ i j c, i < A.K f → j < A.K f → c ≤ 1 → (rows i j c).card ≤ b)
    (hm : ∀ w ∈ X, digs A.M f w ∈ rows (digit A.K f w.1) (digit A.K f w.2) (carry A.M f w)) :
    Branch A X f ((A.K f)^2*b) := by
  classical
  intro z hz; let c := carry A.M f z
  refine ⟨allTags A f (fun i => allTags A f (fun j => (rows i j c).image Prod.fst)),?_,?_⟩
  · rw [pow_two,Nat.mul_assoc]; apply allTags_le; intro i hi; apply allTags_le
    intro j hj; exact card_image_le.trans (hc i j c hi hj (carry_le_one A.hM _ _))
  · intro w hw ep
    have ec : carry A.M f w = c := congrArg (fun p : Pair => (p.1+p.2)/P A.M f) (pref_of_left he hz hw ep)
    apply mem_allTags (Nat.mod_lt _ (A.hK f)); apply mem_allTags (Nat.mod_lt _ (A.hK f))
    exact mem_image_of_mem Prod.fst (ec ▸ hm w hw)

lemma branch_two (h : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (hf : A.Common s t f) :
    Branch A X f (twoCost A V f) :=
  branch_tags (edges_sums he) (fun i j c => A.fiber f i j (digit A.M f n) c) _
    (fun i j c => h.two f i j _ c) (fun _ hw => digs_mem_fiber (he hw) hf)

lemma reached_code (he : X ⊆ A.edges s t n) (hf : A.Common s t f) (v : Key)
    (hv : ∀ z ∈ X, A.keyAt s z.1=v) (w : Pair) (hw : w ∈ X) :
    digs A.M f w ∈ (A.fiber f (digit A.K f w.1) (digit A.K f w.2) (digit A.M f n) (carry A.M f w)).filter
      (fun p => A.code f (digit A.K f w.1) p.1 = v.code f) := by
  apply mem_filter.mpr; refine ⟨digs_mem_fiber (he hw) hf,?_⟩
  exact (code_active hf.1).symm.trans (congrArg (fun k : Key => k.code f) (hv _ hw))

lemma branch_code (h : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (hf : A.Common s t f) (v : Key)
    (hv : ∀ z ∈ X, A.keyAt s z.1=v) : Branch A X f (twoCost A B f) :=
  branch_tags (edges_sums he) (fun i j c => (A.fiber f i j (digit A.M f n) c).filter
    (fun p => A.code f i p.1=v.code f)) _ (fun i j c => h.code f i j _ c _) (reached_code he hf v hv)

/-- No charge for freezing labels when both can be read from a reached prefix. -/
lemma branch_code_read (h : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (hf : A.Common s t f)
    (hd : P A.K (f+1) ∣ P A.M f) (v : Key) (hv : ∀ z ∈ X, A.keyAt s z.1=v) :
    Branch A X f (B f) := by
  intro z hz
  let i := digit A.K f z.1; let j := digit A.K f z.2; let c := carry A.M f z
  refine ⟨((A.fiber f i j (digit A.M f n) c).filter (fun p => A.code f i p.1 = v.code f)).image Prod.fst,
    card_image_le.trans (h.code f _ _ _ _ _ (Nat.mod_lt _ (A.hK _)) (Nat.mod_lt _ (A.hK _)) (carry_le_one A.hM _ _)),?_⟩
  intro w hw ep
  have eqp := pref_of_left (edges_sums he) hz hw ep
  have ei : digit A.K f w.1=i := digit_eq_of_mod hd ep
  have ej : digit A.K f w.2=j := digit_eq_of_mod hd (congrArg Prod.snd eqp)
  have ec : carry A.M f w=c := congrArg (fun p : Pair => (p.1+p.2)/P A.M f) eqp
  have H := reached_code he hf v hv w hw; rw [ei,ej,ec] at H; exact mem_image_of_mem Prod.fst H

end Erdos66.Geom.Remote
