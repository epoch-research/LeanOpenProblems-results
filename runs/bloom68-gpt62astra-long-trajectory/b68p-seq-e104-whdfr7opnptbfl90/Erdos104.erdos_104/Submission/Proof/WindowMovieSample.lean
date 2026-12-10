import Submission.Proof.WindowMovieWalk

/-! Sample each fixed signed strip. The optional keys all refer to *one* parent
catalog. The estimates count distinct nominated names, not active placeholders. -/
namespace Research104.WindowMovie
noncomputable section
open Finset FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {A M : Type*} [Fintype A] [Fintype M]

def endsIn (a b : M → A) (S : Finset M) := S.image a ∪ S.image b

namespace Strip
variable (V : Strip A)
def pairs := ∑ z∈V.events,(pairSet (V.y · z)).card
def issues := ∑ z∈V.events,(V.pool.filter fun x ↦ (x 0,x 1)=V.base z).card

/-- `site` need only be an injection of the pair (time, lifted ordinate). -/
theorem partition (time : M → ℝ) (a b : M → A) (marked : ∀ i,time i∈V.marks) (proper : ∀ i,a i≠b i)
    (equal : ∀ i,V.y (a i) (time i)=V.y (b i) (time i)) (site : Function.Injective fun i ↦ (time i,V.y (a i) (time i)))
    {t : ℕ} (tp : 0<t) (width : V.marks.card≤t) (K : ℕ) : ∃ part : Option A → Finset M,
    (∀ j k,j≠k → Disjoint (part j) (part k)) ∧ (∀ j,(part j).card≤K*t^2) ∧
    (Fintype.card M:ℝ) ≤ (∑ j,((part j).card:ℝ))+2*((V.pairs:ℝ)/t+Fintype.card M*Real.exp (-(K:ℝ))+1) ∧
    (∑ j,((endsIn a b (part j)).card:ℝ)) ≤ 2*((Fintype.card A:ℝ)+3*V.pairs/t+36*V.issues*t+1) := by
  let p : ℝ := (t:ℝ)⁻¹
  have pos : 0<p := inv_pos.mpr (Nat.cast_pos.mpr tp)
  have le1 : p≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast tp)
  obtain ⟨w,m,cost,cap⟩ := V.movie pos
  choose word present good using fun z : V.marks ↦ cap z.val z.property
  let whereAt (i : M) : V.marks := ⟨time i,marked i⟩
  choose row intact mem using fun i ↦ (good (whereAt i)).2 (a i)
  have chooseMark (i : M) := nominate (intact i) ((mem i _).mpr rfl) ((mem i _).mpr (equal i).symm) (proper i)
  choose mark wordEq orient inc using chooseMark
  have actual (i j) (h : j ∈ (mark i).block) : V.y j (time i)=V.y (a i) (time i) := (mem i j).mp (inc i h)
  have read (i) := actual i _ (List.mem_cons_self ..)
  let T : Drawing A M V.marks Unit := {
    whereAt := whereAt, window := fun _ ↦ (), finish := fun _ ↦ w, movie := fun _ ↦ m, slice := word, present := present,
    mark := mark, incoming := wordEq, nodup := fun z ↦ (good z).1, uniqueSite := by
      intro i j h e; have hx : time i=time j := congrArg Subtype.val h; apply site (Prod.ext hx ?_)
      change V.y (a i) (time i)=V.y (a j) (time j); rw [←read i,←read j,e,hx] }
  have ties : T.tieBill≤V.pairs := by
    let B (i : M) := (mark i).block.toFinset
    let dst := V.events.sigma (fun z ↦ pairSet (V.y · z))
    let side (i : M) (g : A) := if g=a i then b i else a i
    let f (u : Sigma (fun _ : M ↦ A)) : Sigma (fun _ : ℝ ↦ A×A) := ⟨time u.1,u.2,side u.1 u.2⟩
    have h : (univ.sigma B).card≤dst.card := by
      apply card_le_card_of_injOn f
      · rintro ⟨i,g⟩ hg; have rg := actual i g (List.mem_toFinset.mp (mem_sigma.mp hg).2)
        refine mem_sigma.mpr ⟨V.mark_event (marked i),?_⟩; simp only [pairSet,mem_filter,mem_univ,true_and]; constructor
        · change g≠ite _ _ _; split <;> grind
        · change V.y g (time i)=V.y (side i g) (time i); dsimp only [side]; split <;> grind
      · rintro ⟨i,g⟩ hi ⟨j,k⟩ hj eq; have hx : time i=time j := congrArg Sigma.fst eq
        have e : g=k := congrArg (fun u : Sigma (fun _ : ℝ ↦ A×A) ↦ u.2.1) eq; subst k
        have ai := actual i g (List.mem_toFinset.mp (mem_sigma.mp hi).2); have aj := actual j g (List.mem_toFinset.mp (mem_sigma.mp hj).2)
        obtain rfl := site (Prod.ext hx (ai.symm.trans ((congrArg (V.y g) hx).trans aj))); rfl
    have sz (i) : (B i).card=(mark i).block.length := List.toFinset_card_of_nodup ((List.nodup_append'.mp (List.nodup_append'.mp (wordEq i ▸ (good _).1)).2.1).1)
    simpa only [Drawing.tieBill,T,card_sigma,sz,pairs,dst] using h
  obtain ⟨s,loss,vis,bins,_⟩ := T.partition t (K*t) (fun j ↦ by cases j; simpa [T] using width) pos le1
  let part (k : Option A) := T.bin s (K*t) () k
  have keep (i : M) : i∉T.lost s (K*t) ↔ i∈part ((mark i).key s) := T.assigned s _ i
  have mass : Fintype.card M ≤ (∑ j,(part j).card)+(T.lost s (K*t)).card := by
    rw [←card_univ]; apply (card_le_card (t := univ.biUnion part ∪ T.lost s (K*t)) ?_).trans
      ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _))
    exact fun i _ ↦ (em (i∈T.lost s (K*t))).elim (mem_union_right _) fun no ↦ mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,(keep i).mp no⟩)
  have same (k : Option A) : endsIn a b (part k) ⊆ T.labels s (K*t) () k := by
    intro g hg; rcases mem_union.mp hg with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h <;> rcases orient i with e|e
    · exact mem_union_left _ (e.1 ▸ mem_image_of_mem (fun i ↦ (mark i).a) hi)
    · exact mem_union_right _ (e.2 ▸ mem_image_of_mem (fun i ↦ (mark i).b) hi)
    · exact mem_union_right _ (e.2 ▸ mem_image_of_mem (fun i ↦ (mark i).b) hi)
    · exact mem_union_left _ (e.1 ▸ mem_image_of_mem (fun i ↦ (mark i).a) hi)
  refine ⟨part,fun i j ne ↦ disjoint_left.mpr fun _ hi hj ↦ ne (T.unique_bin s _ hi hj).2,fun k ↦ (bins () k).trans_eq (by ring),?_,?_⟩
  · have lim : T.lossBill p (K*t) ≤ (V.pairs:ℝ)/t+Fintype.card M*Real.exp (-(K:ℝ)) :=
      add_le_add (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ties) pos.le) (mul_le_mul_of_nonneg_left (clipped_tail tp K) (Nat.cast_nonneg _))
    have h : (Fintype.card M:ℝ) ≤ (∑ j,((part j).card:ℝ))+(T.lost s (K*t)).card := by exact_mod_cast mass
    linarith only [h,loss,lim]
  · have h := (sum_le_sum (s := univ) fun k _ ↦ card_le_card (same k)).trans (by simpa [T] using T.used_labels s (K*t) : (∑ k,(T.labels s (K*t) () k).card)≤(m.used s).card)
    have vis' : ((m.used s).card:ℝ)≤2*(m.budget p+1) := by simpa [Drawing.visitBill,T] using vis
    have c : m.budget p ≤ (Fintype.card A:ℝ)+3*V.pairs/t+36*V.issues*t := by
      dsimp only [toll,p] at cost; simp only [sum_add_distrib,←sum_mul,←sum_div,←mul_sum,←Nat.cast_sum,div_inv_eq_mul] at cost
      dsimp only [pairs,issues,p]; rw [div_eq_mul_inv]; push_cast at *; linarith only [cost]
    have hn : (∑ j,((endsIn a b (part j)).card:ℝ))≤(m.used s).card := by exact_mod_cast h
    linarith only [hn,vis',c]
end Strip
end
end Research104.WindowMovie
