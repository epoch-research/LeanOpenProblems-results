import Submission.HeavyCount713
import Submission.HeavySkeleton713

/-! A bounded matching in each active sandwich. An active port has at most `D`
holes, while its anchor pool has more than `80 + 22*D` vertices. Hence once
22 disjoint physical flags have been fixed, their common center pools still
have room to choose all centers, on the original single vertex type. -/
namespace HeavyTag713.Core
open SimpleGraph Route713 NonFano Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def common (x c : V) := univ.filter fun z => G.Adj x z ∧ G.Adj c z
noncomputable def holes (r x : V) := (G.neighborFinset r).filter fun c => (common G x c).card ≤ 147

def Active (D : ℕ) (r x : V) : Prop :=
  G.Adj r x ∧ 80 + 22*D < G.degree r ∧ (holes G r x).card ≤ D

def Sandwich (D : ℕ) (r t x y : V) : Prop := Active G D r x ∧ G.Adj x y ∧ Active G D t y

private def portIdx : Port → Flag × Bool
  | .pt f => (f,false)
  | .ln f => (f,true)

private theorem portIdx_injective : Function.Injective portIdx := by
  rintro (a|a) (b|b) h <;> simp_all [portIdx]

private theorem flagged_copy {D : ℕ} (r t : V) (f : Flag × Bool → V) (fi : Function.Injective f)
    (good : ∀ a : Flag, Sandwich G D r t (f (a,false)) (f (a,true))) : J ⊑ G := by
  classical
  let a₀ : Flag := ⟨(.p1,.l12),by decide⟩
  let : Nonempty V := ⟨f (a₀,false)⟩
  let anchor : Bool → V := fun b => if b then t else r
  have act (b : Bool) (a : Flag) : Active G D (anchor b) (f (a,b)) := by
    cases b
    · exact (good a).1
    · exact (good a).2.2
  let lost (b : Bool) := univ.biUnion fun a : Flag => holes G (anchor b) (f (a,b))
  have lost_card (b : Bool) : (lost b).card ≤ 22*D := calc
    _ ≤ ∑ a : Flag, (holes G (anchor b) (f (a,b))).card := card_biUnion_le
    _ ≤ ∑ _a : Flag, D := sum_le_sum fun a _ => (act b a).2.2
    _ = _ := by simp
  let pool (b : Bool) := G.neighborFinset (anchor b) \ lost b
  have pool_card (b : Bool) : 80 < (pool b).card := by
    have h := @card_le_card_sdiff_add_card _ (G.neighborFinset (anchor b)) (lost b) _
    rw [card_neighborFinset_eq_degree] at h
    have h₁ := (act b a₀).2.1
    have h₂ := lost_card b
    dsimp only [pool]; omega
  let port := f ∘ portIdx
  have pi : Function.Injective port := fi.comp portIdx_injective
  let P := univ.image port
  have Pc : P.card ≤ 44 := card_image_le.trans (by simp)
  obtain ⟨c,ci,cd,cm⟩ := chooseFresh P (fun a : Vertex => pool (roleSide a)) (fun a => by
    have := pool_card (roleSide a); rw [card_vertex]; omega)
  let T := P ∪ univ.image c
  have Tc : T.card ≤ 59 := by
    have h := card_union_le P (univ.image c)
    have h' : (univ.image c).card ≤ 15 := card_image_le.trans (by rw [card_univ, card_vertex])
    dsimp only [T]; omega
  have proper (p : Port) : 147 < (common G (port p) (c p.role)).card := by
    have h := mem_sdiff.mp (cm p.role)
    by_contra! hn
    apply h.2
    cases p with
    | pt a => exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨h.1, hn⟩⟩
    | ln a => exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨h.1, hn⟩⟩
  obtain ⟨w,wi,wd,wm⟩ := chooseFresh T (fun z : Port × Bool => common G (port z.1) (c z.1.role))
    (fun z => by have := proper z.1; simp only [Fintype.card_prod,card_port,Fintype.card_bool]; omega)
  let mark : Mark → V
    | .center a => c a
    | .witness p b => w (p,b)
  have cT (a : Vertex) : c a ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have pP (p : Port) : port p ∈ P := mem_image_of_mem _ (mem_univ _)
  have pT (p : Port) : port p ∈ T := mem_union_left _ (pP p)
  have mi : Function.Injective mark := by
    intro m m' he
    cases m with
    | center a =>
      cases m' with
      | center a' => exact congrArg Mark.center (ci he)
      | witness p b => change c a = w (p,b) at he; exact (wd (p,b) (he ▸ cT a)).elim
    | witness p b =>
      cases m' with
      | center a => change w (p,b) = c a at he; exact (wd (p,b) (he.symm ▸ cT a)).elim
      | witness p' b' => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (wi he); rfl
  let F := Sum.elim mark port
  have hi : Function.Injective F := mi.sumElim pi (by
    intro m p' he
    cases m with
    | center a => change c a = port p' at he; exact cd a (he.symm ▸ pP p')
    | witness p b => change w (p,b) = port p' at he; exact wd (p,b) (he.symm ▸ pT p'))
  have edge {a b : JLab} (h : JForward a b) : G.Adj (F a) (F b) := by
    cases h with
    | flag a => exact (good a).2.1
    | tc p b => exact (mem_filter.mp (wm (p,b))).2.2
    | tp p b => exact (mem_filter.mp (wm (p,b))).2.1
  exact ⟨{ toHom := ⟨F, fun h => h.elim edge (fun h => (edge h).symm)⟩, injective' := hi }⟩

/-- In every anchor pair, at most 44 labels cover all eligible physical flags. -/
theorem sandwich_cover (hJ : J.Free G) (D : ℕ) (r t : V) :
    ∃ S : Finset V, S.card ≤ 44 ∧ ∀ x y, Sandwich G D r t x y → x ∈ S ∨ y ∈ S := by
  classical
  let : Nonempty V := ⟨r⟩
  by_contra! hn
  apply hJ
  obtain ⟨f,fi,_,hf⟩ := chooseBlocks (B := Flag) (Q := Bool) (∅ : Finset V)
    (fun _ g => Sandwich G D r t (g false) (g true)) (by
      intro _ S hc
      obtain ⟨x,y,hxy,hx,hy⟩ := hn S (by simpa using hc)
      let g : Bool → V := fun b => if b then y else x
      refine ⟨g, ?_, ?_, hxy⟩
      · rintro (_|_) (_|_) he
        · rfl
        · exact (hxy.2.1.ne he).elim
        · exact (hxy.2.1.ne he.symm).elim
        · rfl
      · rintro (_|_); exacts [hx,hy])
  exact flagged_copy G r t f fi hf

/-- Linear (rather than quadratic) upper bound on active-pool edges. -/
theorem sandwich_upper (hJ : J.Free G) (D : ℕ) (r t : V) :
    mass (Sandwich G D r t) ≤ 44 * (G.degree r + G.degree t) := by
  classical
  obtain ⟨S,hS,hcov⟩ := sandwich_cover G hJ D r t
  calc
    _ ≤ mass (fun x y => (x ∈ S ∧ G.Adj t y) ∨ (G.Adj r x ∧ y ∈ S)) := mass_mono (by
      intro x y h; exact (hcov x y h).elim (fun hx => Or.inl ⟨hx,h.2.2.1⟩) (fun hy => Or.inr ⟨h.1.1,hy⟩))
    _ ≤ _ := mass_or_le (fun x y => x ∈ S ∧ G.Adj t y) (fun x y => G.Adj r x ∧ y ∈ S)
    _ = S.card * G.degree t + G.degree r * S.card := by rw [mass_prod,mass_prod,sum_bit_mem,bit_degree,bit_degree]
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (G.degree t) hS, Nat.mul_le_mul_left (G.degree r) hS]

end HeavyTag713.Core
