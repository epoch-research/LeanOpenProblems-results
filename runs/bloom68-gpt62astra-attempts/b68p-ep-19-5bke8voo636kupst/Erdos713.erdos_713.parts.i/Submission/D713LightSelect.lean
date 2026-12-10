import Submission.D713LightRectangle
import Submission.D713LightMass

/-! Obtain a rainbow short template, using the bounded-middle case globally
or the large-middle case within one dense rectangle. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {t q : ℕ} (R : Beds V t) (T : V → Finset V)

omit [Fintype V] in
private theorem colsum (X Y : Finset V) (P : V → V → Prop) :
    ((X ×ˢ Y).filter (fun p ↦ P p.1 p.2)).card = ∑ y ∈ Y, (X.filter fun x ↦ P x y).card := by
  classical
  simp only [card_eq_sum_ones,sum_filter,sum_product]; rw [sum_comm]

private theorem sparse (ht : 112 ≤ t) (hq : q+7 ≤ t) (tok : Tokens T q) (num : Fintype.card V ≤ t^256)
    (mass : t^500 ≤ (univ.filter fun p : V × V ↦ (R.M p.1 p.2).Nonempty).card) : Nonempty (Template R T) := by
  have hp : 1 ≤ t := by omega
  have hn : Nonempty V := by
    obtain ⟨a,_⟩ := card_pos.mp (lt_of_lt_of_le (pow_pos hp 252) R.many); exact ⟨a⟩
  let N y := univ.filter fun x ↦ (R.M x y).Nonempty
  let col x y := if h : (R.M x y).Nonempty then h.choose else x
  have mid {x y} (h : x ∈ N y) : col x y ∈ R.M x y := by
    have h' := (mem_filter.mp h).2; simpa only [col,dif_pos h'] using h'.choose_spec
  let H := univ.filter fun y ↦ t^243 ≤ (N y).card
  have size : t^243 ≤ H.card := by
    have eqn := colsum (univ : Finset V) univ (fun x y ↦ (R.M x y).Nonempty)
    rw [univ_product_univ] at eqn
    have mass' : t^500 ≤ ∑ y, (N y).card := by
      apply mass.trans_eq; convert eqn using 2
      · ext p; simp
      · congr 1; ext x; simp [N]
    have s := split_sum univ (fun y ↦ (N y).card) (t^243) (t^256) (fun y _ ↦ (N y).card_le_univ.trans num)
    rw [card_univ] at s; change _ ≤ _ + H.card*t^256 at s
    have b := mass'.trans s; by_contra! h; have b₁ := Nat.mul_le_mul_right (t^243) num; have b₂ := Nat.mul_le_mul_right (t^256) h.le
    rw [← pow_add] at b₁ b₂; have := slack hp (by omega : 3 ≤ t) (by decide : 499 < 500); have := pow_pos (by omega : 0<t) 499
    norm_num1 at b₁ b₂; omega
  have yc x z : (H.filter fun y ↦ x ∈ N y ∧ col x y = z).card ≤ t^129 := by
    apply (card_le_card (t := R.Y z) ?_).trans (R.ycap _)
    intro y hy; obtain ⟨_,hy,e⟩ := mem_filter.mp hy; exact e ▸ (mem_filter.mp (mid hy)).2.2
  have xc y (_ : y ∈ H) z : ((N y).filter fun x ↦ col x y = z).card ≤ t^129 := by
    apply (card_le_card (t := R.X z) ?_).trans (R.xcap _)
    intro x hx; obtain ⟨hx,e⟩ := mem_filter.mp hx; exact e ▸ (mem_filter.mp (mid hx)).2.1
  have deg y (hy : y ∈ H) : t^242+7*t^129 ≤ (N y).card := by
    apply le_trans _ (mem_filter.mp hy).2
    have lo := slack hp (by omega : 7≤t) (by decide : 129<242); have hi := slack hp (by omega : 2≤t) (by decide : 242<243); omega
  have space : (t^14)^7*(8*((q+7)*(q+7*t^129))) < H.card := by
    have b₁ : q ≤ t^129 := (by omega : q ≤ t).trans (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 129))
    have b₂ : q+7*t^129 ≤ t^130 := by have := slack hp (by omega : 8 ≤ t) (by decide : 129<130); omega
    have b₃ : (q+7)*(q+7*t^129) ≤ t^131 := by simpa only [pow_succ' t 130] using Nat.mul_le_mul hq b₂
    have b₄ : 8*((q+7)*(q+7*t^129)) ≤ t^132 := (Nat.mul_le_mul_left 8 b₃).trans (slack hp (by omega) (by decide))
    have b := Nat.mul_le_mul_left ((t^14)^7) b₄; rw [← pow_mul] at b ⊢; rw [← pow_add] at b; apply b.trans_lt; apply lt_of_lt_of_le _ size
    exact pow_lt_pow_right₀ (by omega) (by decide)
  obtain ⟨P⟩ := rectangle univ H N T col (k := t^14) (s := t^242) univ_nonempty (pow_pos hp _) (by rw [card_univ,← pow_add]; exact num)
    (fun _ _ ↦ subset_univ _) deg xc yc tok space
  exact ⟨⟨P.x,P.y,⟨_,P.rain⟩,fun i j ↦ mid (P.edges i j),P.sep⟩⟩

private theorem denseRect (ht : 112 ≤ t) (hq : q+7 ≤ t) (tok : Tokens T q) {a} (ha : a ∈ R.mid)
    (density : (R.X a ×ˢ R.Y a).card ≤ 2*((R.X a ×ˢ R.Y a).filter fun p ↦ rich R p.1 p.2).card) : Nonempty (Template R T) := by
  let X := R.X a; let Y := R.Y a
  let N y := X.filter fun x ↦ rich R x y
  let H := Y.filter fun y ↦ X.card/4 ≤ (N y).card
  have hx := R.xlo a ha; have hy := R.ylo a ha; change t^124 ≤ X.card at hx; change t^125 ≤ Y.card at hy
  have hp : 1 ≤ t := by omega
  have xb : 112 ≤ X.card := ht.trans ((by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 124) : t ≤ t^124).trans hx)
  have size : Y.card ≤ 4*H.card := by
    change (X ×ˢ Y).card ≤ 2*((X ×ˢ Y).filter _).card at density; rw [colsum,card_product] at density
    have s := split_sum Y (fun y ↦ (N y).card) (X.card/4) X.card (fun _ _ ↦ card_filter_le ..)
    change _ ≤ _ + H.card*X.card at s
    have b := density.trans (Nat.mul_le_mul_left 2 s); have le := Nat.mul_le_mul_left Y.card (Nat.div_mul_le_self X.card 4)
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<X.card)
    rw [mul_add] at b; rw [← Nat.mul_assoc] at le; rw [Nat.mul_comm X.card] at b; rw [Nat.mul_assoc]; omega
  let col (x y : V) := (x,y)
  have xc y (_ : y ∈ H) z : ((N y).filter fun x ↦ col x y = z).card ≤ 1 := card_le_one.mpr fun x hx x' hx' ↦ congrArg Prod.fst ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
  have yc x z : (H.filter fun y ↦ x ∈ N y ∧ col x y = z).card ≤ 1 := card_le_one.mpr fun y hy y' hy' ↦ congrArg Prod.snd ((mem_filter.mp hy).2.2.trans (mem_filter.mp hy').2.2.symm)
  have space : t^7*(8*((q+7)*(q+7*1))) < H.card := by
    have b : 4*(t^7*(8*((q+7)*(q+7*1)))) ≤ 32*t^9 := by
      rw [mul_one]; calc
        _ ≤ 4*(t^7*(8*(t*t))) := by gcongr
        _ = _ := by ring
    have e := (b.trans (slack hp (by omega) (by decide : 9<10))).trans_lt (pow_lt_pow_right₀ (by omega : 1<t) (by decide : 10<125))
    omega
  obtain ⟨P⟩ := rectangle X H N T col (k := t) (s := X.card/8) (card_pos.mp (by omega)) (by omega) (by
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)); omega)
    (fun _ _ ↦ filter_subset ..) (fun y hy ↦ le_trans (by omega : X.card/8+7*1 ≤ X.card/4) (mem_filter.mp hy).2) (by convert xc using 5; ext; simp) (by convert yc using 4; ext; simp) tok space
  let pool (p : Fin 7 × Fin 8) := R.M (P.x p.1) (P.y p.2)
  have hall (s : Finset (Fin 7 × Fin 8)) : s.card ≤ (s.biUnion pool).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩; · simp
    have le : 56 ≤ (pool i).card := (mem_filter.mp (P.edges i.1 i.2)).2
    exact (s.card_le_univ.trans_eq (by simp : Fintype.card (Fin 7 × Fin 8) = 56)).trans (le.trans (card_le_card (subset_biUnion_of_mem pool hi)))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  exact ⟨⟨P.x,P.y,⟨f,inj⟩,fun i j ↦ mem (i,j),P.sep⟩⟩

theorem template (ht : 112 ≤ t) (hq : q+7 ≤ t) (tok : Tokens T q) (num : Fintype.card V ≤ t^256) : Nonempty (Template R T) := by
  rcases alternative R ht with m|⟨a,ha,d⟩
  · exact sparse R T ht hq tok num m
  · exact denseRect R T ht hq tok ha d
end
end D713.Pack.Light
