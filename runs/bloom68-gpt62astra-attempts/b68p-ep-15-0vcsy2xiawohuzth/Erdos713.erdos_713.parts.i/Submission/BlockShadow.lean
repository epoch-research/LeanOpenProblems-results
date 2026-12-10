import Submission.BlockPaths

/-! From many usable endpoint pairs to the private three-path shadow. We overprovide
one path per nonhub spread slot, including the blank slots on the degree-two lines. -/
namespace E713.Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev drcSize (d : ℕ) := 32*(d+1) + 7*(2*d)*(4*d)^8 + 1

/-- Sample eight distinct line anchors in a directed dense relation. Seven distinct
points remain in their common neighborhood, without assuming symmetry. -/
lemma biclique (R : V → V → Prop) (d : ℕ) (size : drcSize d ≤ Fintype.card V)
    (dens : (Fintype.card V)^2 ≤ d*(pairs R univ univ).card) :
    ∃ (a : Ln ↪ V) (b : Pt ↪ V), ∀ l p, R (a l) (b p) := by
  let n := Fintype.card V
  let Q (x y : V) := R y x
  let D (x : V) := (row Q univ x).card
  let U := univ.filter (fun x => n ≤ 2*d*D x)
  have swap : (pairs R univ univ).card = ∑ x, D x := by simp only [card_pairs,D,row,Q,card_filter]; rw [sum_comm]
  have per (x : V) : 2*d*D x ≤ n + if x ∈ U then 2*d*n else 0 := by
    by_cases h : n ≤ 2*d*D x
    · have bound : D x ≤ n := card_le_univ _
      simp [U,h]; exact (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left ..)
    · simp [U,h]; omega
  have total := sum_le_sum (s := univ) (fun x _ => per x)
  simp only [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at total
  rw [swap] at dens
  change drcSize d ≤ n at size; change n^2 ≤ _ at dens
  change _ ≤ n*n + 2*d*(U.card*n) at total
  have np : 0 < n := by dsimp [drcSize] at size; omega
  have du : n ≤ 2*d*U.card := Nat.le_of_mul_le_mul_right (c := n) (by nlinarith only [total,dens]) np
  have pos : 0 < ∑ _x ∈ U, (1:ℕ) := by simp; by_contra! h; simp [h] at du; omega
  obtain ⟨a,S,_,_,_,hr,score⟩ := sampleAnchors univ U Q (fun _ => 1) (4*d) id pos (by simpa using np) (by
    intro F hF x hx
    have rows : n ≤ 2*d*D x := (mem_filter.mp hx).2
    have sub : row Q univ x \ F ⊆ row Q (univ \ id F) x := by intro y hy; simpa [row,and_assoc,and_left_comm,and_comm] using hy
    have bd := (card_le_card_sdiff_add_card (s := row Q univ x) (t := F)).trans (Nat.add_le_add_right (card_le_card sub) _)
    change D x ≤ _ at bd; rw [card_univ]; change n ≤ _
    dsimp [drcSize] at size; nlinarith only [rows,Nat.mul_le_mul_left (4*d) bd,Nat.mul_le_mul_left (4*d) hF,size,Nat.zero_le (7*(2*d)*(4*d)^8)])
      (fun _ => Subset.rfl) (fun _ _ => True) (by simp) (by simp)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at score
  have ord : 7 ≤ S.card := by
    by_contra! h; have up := du.trans (Nat.mul_le_mul_left _ score); have dp : 0 < 2*d*(4*d)^8 := by
      have hd : d ≠ 0 := by rintro rfl; simp at du; omega
      positivity
    dsimp [drcSize] at size; nlinarith only [up,Nat.mul_lt_mul_of_pos_left h dp,size]
  obtain ⟨b⟩ := Embedding.nonempty_of_card_le (α := Pt) (β := ↥S) (by simpa [Pt] using ord)
  exact ⟨a,b.trans (Function.Embedding.subtype _),fun l p => hr _ (b p).property l⟩

abbrev Edge (J : Net V) (x y : V) := (x,y) ∈ J ∨ (y,x) ∈ J
omit [Fintype V] in
lemma edge_symm {J : Net V} {x y : V} (h : Edge J x y) : Edge J y x := h.symm

inductive Core
  | line (l : Ln) | point (p : Pt) | via (l : Ln) (i : Fin 3) (second : Bool)
  deriving DecidableEq, Fintype

def coreSide : Core → Bool
  | .line _ => true | .point _ => false | .via _ _ t => t

def coreArc : Core → Core → Bool
  | .line l, .via k _ false => l == k
  | .via l i false, .via k j true => l == k && i == j
  | .via l i true, .point p => stage l i == p
  | _, _ => false

def coreLink (a b : Core) := coreArc a b || coreArc b a

structure Model (J : Net V) (col : V → Bool) {A : Type*} (side : A → Bool) (rel : A → A → Bool) where
  lab : A ↪ V
  shore : ∀ a, col (lab a) = side a
  live : ∀ a, ∃ y, Edge J (lab a) y
  link : ∀ a b, rel a b = true → Edge J (lab a) (lab b)

/-- Embed the three-path replacement, on specified shores. All interior labels are
packed in one ordinary label space, avoiding all terminal bases. -/
theorem privateShadow {G : SimpleGraph V} {J : Net V} {col : V → Bool} {T b d : ℕ}
    (sub : ∀ ⦃x y⦄, (x,y) ∈ J → G.Adj x y)
    (shore : ∀ ⦃x y⦄, (x,y) ∈ J → col x = true ∧ col y = false)
    (room : 100 ≤ b) (size : drcSize d ≤ Fintype.card V)
    (dens : (Fintype.card V)^2 ≤ d*(pairs (usable G J T b) univ univ).card) :
    Nonempty (Model J col coreSide coreLink) := by
  obtain ⟨a,c,ac⟩ := biclique _ d size dens
  let : Nonempty V := ⟨a 0⟩
  have ends (l : Ln) (p : Pt) : col (a l) = true ∧ col (c p) = false ∧
      (∃ y, Edge J (a l) y) ∧ ∃ x, Edge J (c p) x := by
    obtain ⟨v,_,w,_,av,_,wc⟩ := route sub (ac l p) ∅ (by simp)
    exact ⟨(shore av).1,(shore wc).2,⟨v,Or.inl av⟩,w,Or.inr wc⟩
  let F := univ.image a ∪ univ.image c
  have budget : F.card + Fintype.card (Ln × Fin 3)*Fintype.card Bool ≤ b := by
    have h := (card_union_le ..).trans (Nat.add_le_add (card_image_le (f := a) (s := univ)) (card_image_le (f := c) (s := univ)))
    change F.card ≤ _ at h; simp [Ln,Pt] at h ⊢; omega
  let P (li : Ln × Fin 3) (f : Bool → V) := (a li.1,f false) ∈ J ∧ (f true,f false) ∈ J ∧ (f true,c (stage li.1 li.2)) ∈ J
  obtain ⟨f,inj,fresh,ok⟩ := pack F b budget P (by
    intro li Z hZ; obtain ⟨v,hv,w,hw,av,wv,wc⟩ := route sub (ac li.1 (stage li.1 li.2)) Z hZ
    refine ⟨fun t => cond t w v,?_,?_,av,wv,wc⟩
    · intro i j eq; cases i <;> cases j <;> simp_all [(sub wv).ne,Ne.symm (sub wv).ne]
    · intro i; cases i <;> assumption)
  let g : Core → V
    | .line l => a l
    | .point p => c p
    | .via l i t => f (l,i) t
  have acne (l : Ln) (p : Pt) : a l ≠ c p := by
    intro eq; have h := (ends l p).1; rw [eq,(ends l p).2.1] at h; cases h
  have fa (l i t k) : f (l,i) t ≠ a k := fun eq => fresh (l,i) t (mem_union_left _ (eq ▸ mem_image_of_mem _ (mem_univ k)))
  have fc (l i t p) : f (l,i) t ≠ c p := fun eq => fresh (l,i) t (mem_union_right _ (eq ▸ mem_image_of_mem _ (mem_univ p)))
  have gi : Injective g := by
    intro x y eq; cases x <;> cases y <;> dsimp [g] at eq
    all_goals first | exact congrArg _ (a.injective eq) | exact congrArg _ (c.injective eq)
                    | exact (acne _ _ eq).elim | exact (acne _ _ eq.symm).elim
                    | exact (fa _ _ _ _ eq).elim | exact (fa _ _ _ _ eq.symm).elim
                    | exact (fc _ _ _ _ eq).elim | exact (fc _ _ _ _ eq.symm).elim | skip
    have e := inj (a₁ := ((_,_),_)) (a₂ := ((_,_),_)) eq; cases e; rfl
  have arc (x y) (h : coreArc x y = true) : Edge J (g x) (g y) := by
    cases x with
    | point p => cases y <;> cases h
    | line l =>
      cases y with
      | via k j t =>
        cases t <;> simp only [coreArc,beq_iff_eq,Bool.false_eq_true] at h
        subst k; exact Or.inl (ok (l,j)).1
      | _ => cases h
    | via l i t =>
      cases y with
      | line _ => cases t <;> cases h
      | via k j u =>
        cases t <;> cases u <;> simp only [coreArc,Bool.and_eq_true,beq_iff_eq,Bool.false_eq_true] at h
        obtain ⟨rfl,rfl⟩ := h; exact Or.inr (ok (l,i)).2.1
      | point p =>
        cases t <;> simp only [coreArc,beq_iff_eq,Bool.false_eq_true] at h
        subst p; exact Or.inl (ok (l,i)).2.2
  refine ⟨⟨⟨g,gi⟩,?_,?_,fun x y h => ?_⟩⟩
  · intro x; cases x with
    | line l => exact (ends l 0).1
    | point p => exact (ends 0 p).2.1
    | via l i t => cases t; exact (shore (ok (l,i)).1).2; exact (shore (ok (l,i)).2.1).1
  · intro x; cases x with
    | line l => exact (ends l 0).2.2.1
    | point p => exact (ends 0 p).2.2.2
    | via l i t => cases t; exact ⟨_,Or.inr (ok (l,i)).1⟩; exact ⟨_,Or.inl (ok (l,i)).2.1⟩
  · obtain h|h := Bool.or_eq_true_iff.mp h; exact arc x y h; exact edge_symm (arc y x h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every actual flag uses the indicated nonhub path on its line. -/
theorem slot_routing : ∀ p l, (p,l) ∈ flags → ∃ i, stage l i = p ∧ lslot p l = i.succ := by decide

end
end E713.Block
