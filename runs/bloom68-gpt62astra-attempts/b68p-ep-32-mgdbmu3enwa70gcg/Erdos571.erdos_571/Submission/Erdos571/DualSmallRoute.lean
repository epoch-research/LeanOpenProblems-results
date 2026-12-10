import Submission.Erdos571.DualInputs

/-! Finite counting tools for open routes. Restricting a route to a prescribed
interval preserves its two endpoints. The two remaining pieces are rooted
routes, even if the interval lies at one boundary or has length zero. -/
namespace E571Work.Dual.Small
open Finset Function
noncomputable section
open scoped Classical

variable {V M : Type}

lemma real_fibres {A I : Type*} [DecidableEq I] (S : Finset A) (T : Finset I) (f : A → I)
    (hf : ∀ a ∈ S, f a ∈ T) : (S.card : ℝ) = ∑ i ∈ T, ((S.filter (fun a ↦ f a = i)).card : ℝ) := by
  exact_mod_cast card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) hf

lemma real_cover {A I : Type*} (S : Finset A) (T : Finset I) (F : I → Finset A)
    (h : ∀ a ∈ S, ∃ i ∈ T, a ∈ F i) : (S.card : ℝ) ≤ ∑ i ∈ T, ((F i).card : ℝ) := by
  have hs : S ⊆ T.biUnion F := fun a ha ↦ mem_biUnion.mpr (h a ha)
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

lemma card_cover_const {A I : Type*} [Fintype I] (S : Finset A) (F : I → Finset A) (D : ℕ)
    (h : ∀ a ∈ S, ∃ i, a ∈ F i) (hc : ∀ i, (F i).card ≤ D) : S.card ≤ Fintype.card I * D := by
  have hs : S ⊆ univ.biUnion F := by
    intro a ha; obtain ⟨i,hi⟩ := h a ha; exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  simpa using (sum_le_sum (s := univ) (f := fun i ↦ (F i).card) (g := fun _ ↦ D) (fun i _ ↦ hc i))

/-- A vertex specified by a natural offset. -/
def pt {n : ℕ} (p : Route V n) (a : ℕ) (h : a ≤ n) : V := p ⟨a,by omega⟩

/-- Closed vertex interval `[a,a+j]` of an open route. -/
def seg {n : ℕ} (p : Route V n) (a j : ℕ) (h : a+j ≤ n) : Route V j :=
  fun t ↦ pt p (a+t.val) (by omega)

@[simp] lemma seg_start {n a j : ℕ} (p : Route V n) (h : a+j ≤ n) :
    seg p a j h 0 = pt p a (by omega) := by simp [seg]
@[simp] lemma seg_stop {n a j : ℕ} (p : Route V n) (h : a+j ≤ n) :
    seg p a j h (Fin.last j) = pt p (a+j) h := rfl

lemma seg_adj {n a j : ℕ} {p : Route V n} {H : Host V M} (hp : adjRoute H p) (h : a+j ≤ n) :
    adjRoute H (seg p a j h) := fun i ↦ hp ⟨a+i.val,by omega⟩

lemma seg_eq_at {n a j : ℕ} {p q : Route V n} {h : a+j ≤ n}
    (he : seg p a j h = seg q a j h) (t : Fin (n+1)) (hl : a ≤ t.val) (hr : t.val ≤ a+j) :
    p t = q t := by
  let i : Fin (j+1) := ⟨t.val-a,by omega⟩
  have hi : (⟨a+i.val,by have := i.isLt; omega⟩ : Fin (n+1)) = t := Fin.ext (by dsimp [i]; omega)
  have hh := congrFun he i
  change p _ = q _ at hh
  simpa only [hi] using hh

lemma mem_routes [Fintype V] (H : Host V M) {n : ℕ} {p : Route V n} {x y : V} :
    p ∈ routes H n x y ↔ adjRoute H p ∧ p 0 = x ∧ p (Fin.last n) = y := by simp [routes]

lemma seg_mem [Fintype V] (H : Host V M) {n a j : ℕ} {p : Route V n} (hp : adjRoute H p)
    (h : a+j ≤ n) : seg p a j h ∈ routes H j (pt p a (by omega)) (pt p (a+j) h) :=
  (mem_routes H).mpr ⟨seg_adj hp h, seg_start _ _,rfl⟩

/-- All routes with prescribed *first* vertex. -/
def rooted [Fintype V] (H : Host V M) (n : ℕ) (x : V) : Finset (Route V n) :=
  univ.filter (fun p ↦ adjRoute H p ∧ p 0 = x)

lemma mem_rooted [Fintype V] (H : Host V M) {n : ℕ} {x : V} {p : Route V n} :
    p ∈ rooted H n x ↔ adjRoute H p ∧ p 0 = x := by simp [rooted]

/-- Delete the final step. -/
def chop {n : ℕ} (p : Route V (n+1)) : Route V n := fun i ↦ p i.castSucc

lemma chop_adj {n : ℕ} {H : Host V M} {p : Route V (n+1)} (hp : adjRoute H p) : adjRoute H (chop p) :=
  fun i ↦ hp i.castSucc

lemma rooted_le [Fintype V] (H : Host V M) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ x, (H.G.degree x : ℝ) ≤ D)
    (n : ℕ) (x : V) : ((rooted H n x).card : ℝ) ≤ D^n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_le_one]; apply card_le_one.mpr
    intro p hp q hq; funext i; rw [show i = 0 by apply Fin.ext; change i.val = 0; omega]
    exact ((mem_rooted H).mp hp).2.trans ((mem_rooted H).mp hq).2.symm
  | succ n ih =>
    let S := rooted H (n+1) x
    have hf (p) (hp : p ∈ S) : chop p ∈ rooted H n x := by
      obtain ⟨ha,hx⟩ := (mem_rooted H).mp hp
      exact (mem_rooted H).mpr ⟨chop_adj ha,hx⟩
    have hc (q : Route V n) : ((S.filter (fun p ↦ chop p = q)).card : ℝ) ≤ D := by
      apply le_trans _ (hd (q (Fin.last n))); apply Nat.cast_le.mpr
      change _ ≤ (H.G.neighborFinset (q (Fin.last n))).card
      apply card_le_card_of_injOn (fun p : Route V (n+1) ↦ p (Fin.last (n+1)))
      · intro p hp; obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
        apply (H.G.mem_neighborFinset _ _).mpr; rw [← h₂]
        exact ((mem_rooted H).mp h₁).1 (Fin.last n)
      · intro p hp r hr he; funext i; cases i using Fin.lastCases with
        | last => exact he
        | cast i => exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) i
    calc (S.card : ℝ) = _ := real_fibres S (rooted H n x) chop hf
         _ ≤ ∑ _q ∈ rooted H n x, D := sum_le_sum fun q _ ↦ hc q
         _ = ((rooted H n x).card : ℝ) * D := by simp
         _ ≤ _ := by rw [pow_succ]; gcongr

/-- Number of full routes realizing *one given* subroute. Read the prefix
backwards, so both complementary pieces have a prescribed first vertex. -/
lemma extension_fibre [Fintype V] (H : Host V M) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x, (H.G.degree x : ℝ) ≤ D) {n a j : ℕ} (h : a+j ≤ n)
    (S : Finset (Route V n)) (ha : ∀ p ∈ S, adjRoute H p) (q : Route V j) :
    ((S.filter (fun p ↦ seg p a j h = q)).card : ℝ) ≤ D^(n-j) := by
  let r := n-(a+j)
  have hh : (a+j)+r ≤ n := by dsimp [r]; omega
  let pre (p : Route V n) : Route V a := seg p 0 a (by omega) ∘ Fin.rev
  let post (p : Route V n) : Route V r := seg p (a+j) r hh
  let A := rooted H a (q 0)
  let T := rooted H r (q (Fin.last j))
  have inj : (S.filter (fun p ↦ seg p a j h = q)).card ≤ (A ×ˢ T).card := by
    apply card_le_card_of_injOn (fun p ↦ (pre p,post p))
    · intro p hp; obtain ⟨hs,he⟩ := mem_filter.mp hp
      apply mem_product.mpr; constructor <;> apply (mem_rooted H).mpr
      · constructor
        · intro i; simpa only [pre,comp_apply,Fin.rev_castSucc,Fin.rev_succ] using
            (seg_adj (ha p hs) (a := 0) (j := a) (by omega) i.rev).symm
        · simpa [pre,seg] using congrFun he 0
      · refine ⟨seg_adj (ha p hs) hh,?_⟩
        simpa [post,seg] using congrFun he (Fin.last j)
    · intro p hp p' hp' he; have he₁ : pre p = pre p' := congrArg Prod.fst he
      have he₂ : post p = post p' := congrArg Prod.snd he
      have he₀ : seg p 0 a (by omega) = seg p' 0 a (by omega) := by
        funext i; simpa [pre] using congrFun he₁ i.rev
      funext t; by_cases h₁ : t.val ≤ a
      · exact seg_eq_at he₀ t (by omega) (by omega)
      by_cases h₂ : t.val ≤ a+j
      · exact seg_eq_at ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) t (by omega) h₂
      · exact seg_eq_at he₂ t (by omega) (by dsimp [r]; omega)
  rw [card_product] at inj
  calc _ ≤ (A.card : ℝ) * T.card := by exact_mod_cast inj
       _ ≤ D^a * D^r := mul_le_mul (rooted_le H hD hd _ _) (rooted_le H hD hd _ _) (by positivity) (pow_nonneg hD _)
       _ = _ := by rw [← pow_add, show a+r = n-j by dsimp [r]; omega]

/-- Extension of a family of exceptional subroutes, without replacing its
endpoint-prescribed count by a count with free endpoints. -/
lemma extension_le [Fintype V] (H : Host V M) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x, (H.G.degree x : ℝ) ≤ D) {n a j : ℕ} (h : a+j ≤ n)
    (S : Finset (Route V n)) (F : Finset (Route V j)) (ha : ∀ p ∈ S, adjRoute H p)
    (hf : ∀ p ∈ S, seg p a j h ∈ F) : (S.card : ℝ) ≤ F.card * D^(n-j) := by
  rw [real_fibres S F (fun p ↦ seg p a j h) hf]
  simpa using sum_le_sum (s := F) (fun q _ ↦ extension_fibre H hD hd h S ha q)

end
end E571Work.Dual.Small
