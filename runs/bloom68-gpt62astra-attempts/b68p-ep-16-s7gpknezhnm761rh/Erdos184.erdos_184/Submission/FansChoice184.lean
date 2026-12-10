import Submission.Scene184

/-! Balanced fans and their reserve of physical edges. -/
namespace EG184
open Finset
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u

/-- Choose `k` distinct elements for each request, using each element at most
`L` times. The total supply of incidences allows at most `b` saturated elements. -/
private theorem balanced_selection {I W : Type*} (R : Finset I) (stock : I → Finset W)
    (k L b : ℕ) (hL : 0 < L) (budget : R.card * k ≤ b * L)
    (enough : ∀ i ∈ R, k + b ≤ (stock i).card) :
    ∃ f : I → Finset W, (∀ i ∈ R, f i ⊆ stock i ∧ (f i).card = k) ∧
      ∀ y, (R.filter (fun i => y ∈ f i)).card ≤ L := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert q S hq ih =>
    have sub : S ⊆ insert q S := subset_insert ..
    have oldBudget := (Nat.mul_le_mul_right k (card_le_card sub)).trans budget
    obtain ⟨f, hf, load⟩ := ih oldBudget (fun i hi => enough i (sub hi))
    let sat := (stock q).filter (fun y => L ≤ (S.filter (fun i => y ∈ f i)).card)
    have mass : sat.card * L ≤ S.card * k := by
      apply card_mul_le_card_mul (fun y i => y ∈ f i)
      · exact fun y hy => (mem_filter.mp hy).2
      · intro i hi
        apply (card_le_card ?_).trans_eq (hf i hi).2
        exact fun _ hy => (mem_filter.mp hy).2
    have few := Nat.le_of_mul_le_mul_right (mass.trans oldBudget) hL
    have available : k ≤ (stock q \ sat).card := by
      have := card_le_card_sdiff_add_card (s := stock q) (t := sat)
      have := enough q (mem_insert_self ..)
      omega
    obtain ⟨a, ha, size⟩ := exists_subset_card_eq available
    let f' (i : I) := if i = q then a else f i
    have newq : f' q = a := by simp [f']
    have old (i : I) (hi : i ∈ S) : f' i = f i :=
      if_neg (fun h : i = q => hq (h ▸ hi))
    refine ⟨f', ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact newq ▸ ⟨ha.trans (sdiff_subset ..), size⟩
      · exact old i hi ▸ hf i hi
    · intro y
      have same : S.filter (fun i => y ∈ f' i) = S.filter (fun i => y ∈ f i) :=
        filter_congr (fun i hi => by rw [old i hi])
      rw [filter_insert, same, newq]
      split_ifs with hy
      · obtain ⟨hqy, hn⟩ := mem_sdiff.mp (ha hy)
        have low : (S.filter (fun i => y ∈ f i)).card < L :=
          lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hqy,h⟩)
        exact (card_insert_le ..).trans low
      · exact load y

variable {V : Type u} {t : ℕ}

private theorem active_sub (J : Scene V t) (B : Smooth J) (P : Painted J B) :
    active J B.Z P.col ⊆ J.U :=
  (filter_subset ..).trans ((sdiff_subset ..).trans J.core_sub)

/-- Balanced fans exist with a threshold independent of the vertex type. -/
theorem fans_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ (J : Scene V t) (B : Smooth J) (P : Painted J B), Nonempty (Fans J B P) := by
  classical
  refine ⟨4 * cap184, ?_⟩
  intro V _ t ht J B P
  let A := active J B.Z P.col
  let R := (univ : Finset Bool) ×ˢ A
  let stock (q : Bool × V) := (nb J.E (J.cell q.2) q.2 ∩ colorSet J P.col (Ycol q.1)) \ B.Z
  have ht₃ : 3 ≤ t := le_trans (by decide) ht
  have ht₁ : 1 ≤ t := by omega
  have acard : A.card ≤ 2*t^1000 := (card_le_card (active_sub J B P)).trans J.hi
  -- Bounding the saturated vertices by t^951 costs only one extra power
  -- beyond t^1000 in the total incidence budget.
  have budget : R.card * cap184 ≤ t^951 * t^50 := calc
    _ = (2*A.card)*cap184 := by simp [R]
    _ ≤ (2*(2*t^1000))*cap184 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ acard)
    _ = (4*cap184)*t^1000 := by rw [← mul_assoc 2 2, show (2:ℕ)*2 = 4 from rfl]; ac_rfl
    _ ≤ t^951 * t^50 := by
      rw [← pow_add]; exact Router.scale_le ht₁ ht (by decide)
  have enough (q : Bool × V) (hq : q ∈ R) : cap184 + t^951 ≤ (stock q).card := by
    have hx : q.2 ∈ A := (mem_product.mp hq).2
    have hcore := J.core_spec (mem_sdiff.mp (mem_filter.mp hx).1).1
    have paint := P.fans (J.cell q.2) hcore.1 q.2 hcore.2 q.1
    have hz := B.small.trans (Nat.pow_le_pow_right ht₁ (by decide : 440 ≤ 951))
    have hcap : cap184 ≤ t^951 := by
      simpa only [pow_zero, mul_one] using
        Router.scale_le ht₁ (by omega : cap184 ≤ t) (by decide : 0+1 ≤ 951)
    have space := Router.scale_le ht₁ ht₃ (by decide : 951+1 ≤ 980)
    have loss : t^980 ≤ (stock q).card + B.Z.card := paint.trans card_le_card_sdiff_add_card
    omega
  obtain ⟨f, hf, load⟩ := balanced_selection R stock cap184 (t^50) (t^951)
    (pow_pos (by omega) _) budget enough
  have req (x : V) (hx : x ∈ A) (g : Bool) : (g,x) ∈ R := mem_product.mpr ⟨mem_univ _,hx⟩
  exact ⟨⟨fun x g => f (g,x), fun x hx g => (hf _ (req x hx g)).1,
    fun x hx g => (hf _ (req x hx g)).2, fun y => by
      simpa only [R, card_filter, sum_product] using load y⟩⟩

namespace Fans
variable {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P)

/-- Incoming load in the equivalent single-finset-of-requests form. -/
theorem load_pairs (y : V) :
    (((univ : Finset Bool) ×ˢ active J B.Z P.col).filter (fun q => y ∈ F.fan q.2 q.1)).card ≤
      t^50 := by simpa only [card_filter, sum_product] using F.load y

theorem fan_edge {x y : V} {g : Bool} (hx : x ∈ active J B.Z P.col) (hy : y ∈ F.fan x g) :
    s(x,y) ∈ J.E :=
  (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (F.spec x hx g hy)).1).1).2

theorem fan_color {x y : V} {g : Bool} (hx : x ∈ active J B.Z P.col) (hy : y ∈ F.fan x g) :
    P.col y = Ycol g :=
  (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (F.spec x hx g hy)).1).2).2

theorem fan_not_active {x y : V} {g : Bool} (hx : x ∈ active J B.Z P.col) (hy : y ∈ F.fan x g) :
    y ∉ active J B.Z P.col := by
  intro ha
  have h : Ycol g = 0 := (F.fan_color hx hy).symm.trans (mem_filter.mp ha).2
  exact (show Ycol g ≠ 0 by cases g <;> decide) h

theorem mem_reserve_iff {e : Sym2 V} : e ∈ reserve F ↔
    ∃ x ∈ active J B.Z P.col, ∃ g, ∃ y ∈ F.fan x g, s(x,y) = e := by
  simp only [reserve, mem_biUnion, mem_univ, true_and, mem_image]

theorem arm_mem_reserve {x y : V} {g : Bool} (hx : x ∈ active J B.Z P.col) (hy : y ∈ F.fan x g) :
    s(x,y) ∈ reserve F := F.mem_reserve_iff.mpr ⟨x, hx, g, y, hy, rfl⟩

theorem reserve_subset : reserve F ⊆ J.E := by
  intro e he
  obtain ⟨_, hx, _, _, hy, rfl⟩ := F.mem_reserve_iff.mp he
  exact F.fan_edge hx hy

theorem reserve_incident {e : Sym2 V} (he : e ∈ reserve F) :
    ∃ x ∈ active J B.Z P.col, x ∈ e := by
  obtain ⟨x, hx, _, _, _, rfl⟩ := F.mem_reserve_iff.mp he
  exact ⟨x, hx, Sym2.mem_mk_left ..⟩

theorem reserve_card_le : (reserve F).card ≤ 2 * cap184 * J.U.card := calc
  _ ≤ ∑ x ∈ active J B.Z P.col,
        (univ.biUnion (fun g => (F.fan x g).image (fun y => s(x,y)))).card := card_biUnion_le
  _ ≤ ∑ _x ∈ active J B.Z P.col, 2*cap184 := by
    apply sum_le_sum
    intro x hx
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _g : Bool, cap184 := sum_le_sum fun g _ => card_image_le.trans_eq (F.size x hx g)
      _ = _ := by simp
  _ = 2*cap184 * (active J B.Z P.col).card := by simp [mul_comm]
  _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (active_sub J B P))

end Fans
end EG184
