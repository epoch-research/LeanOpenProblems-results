import Submission.Rich

/-!
# A policy for light paths

We will ask a walk that uses a rich pair of endpoints to have many choices
of either endpoint giving such a pair. Two other restrictions will be useful
for very short paths. In particular, when at a vertex `a`, we can orient each
pair `x,b` of neighbors so that if `x` is secondary-active at `b`, then `b`
is secondary-active at `x`.
-/
namespace Erdos571
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace Safe
variable {V : Type} [Fintype V]

/-- `S a` is primary activity in `a`'s neighborhood and `T a` is secondary
activity (one less in the length). -/
abbrev S (G : SimpleGraph V) (Z k D q : ℕ) := Active G Z D (4*q) k
abbrev T (G : SimpleGraph V) (Z k D q : ℕ) := Active G Z D q (k-1)

def U (G : SimpleGraph V) (Z k D q : ℕ) (a x : V) : Prop :=
  S G Z k D q a x ∨ T G Z k D q a x

/-- Parameters controlled independently of the size of the host. In particular,
`C` is an absolute bound rather than a small fraction of `D`. -/
structure Caps (G : SimpleGraph V) (Z k D q C : ℕ) : Prop where
  degree : ∀ x, #(ng G x) ≤ D
  pos : 0 < C
  big : q * (Z+2) < D
  thin : ∀ x a, x ≠ a → #((ng G a).filter (S G Z k D q x)) ≤ C
  down : ∀ x a, ¬S G Z k D q x a → #((ng G a).filter (T G Z k D q x)) ≤ C

def rules (G : SimpleGraph V) (Z k D q B : ℕ) : Rules V where
  turn x b := T G Z k D q b x → T G Z k D q x b
  total x b := by tauto
  bad x a y := U G Z k D q a x ∧ U G Z k D q a y ∧ B < #(ng G x ∩ ng G y)
  ban x a y := (y = x ∨ (x ≠ a ∧ S G Z k D q x y)) ∨
    ∃ t ≤ k, Rich G Z t x y ∧ ¬Active G Z D q t a x
  diag _ _ := .inl (.inl rfl)

variable {G : SimpleGraph V} {Z k D q C m B : ℕ}

lemma Caps.both (cap : Caps G Z k D q C) (a b : V) (hne : a ≠ b) (hs : ¬S G Z k D q a b) :
    #((ng G b).filter (U G Z k D q a)) ≤ 2*C := by
  rw [two_mul]
  have sub : (ng G b).filter (U G Z k D q a) ⊆
      (ng G b).filter (S G Z k D q a) ∪ (ng G b).filter (T G Z k D q a) := by
    intro y hy
    obtain ⟨hy,h|h⟩ := mem_filter.mp hy
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hy,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (cap.thin a b hne) (cap.down a b hs)))

/-- Few two-step walks have both endpoints active at the center, yet have
large codegree. Count common neighbors `b` of their endpoints `x,y`. Except for
the center `a` and at most `C` exceptions, each `b` allows at most `2*C` values
of `y` per `x`. -/
lemma Caps.bad_fiber (cap : Caps G Z k D q C) (hb : 2*m*C+C+1 ≤ B)
    (x a : V) (hx : G.Adj a x) :
    m * #((ng G a).filter ((rules G Z k D q B).bad x a)) ≤ D := by
  let r := rules G Z k D q B
  let w := (ng G a).filter (r.bad x a)
  let e := insert a ((ng G x).filter (S G Z k D q a))
  have he : #e ≤ C+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (cap.thin a x hx.ne) 1)
  let v := ng G x \ e
  have count : #w * (2*m*C) ≤ #v * (2*C) := by
    have large (y) (hy : y ∈ w) : 2*m*C ≤ #(v.filter (G.Adj y)) := by
      have sub : ng G x ∩ ng G y ⊆ v.filter (G.Adj y) ∪ e := by
        intro b h
        obtain ⟨hbx,hby⟩ := mem_inter.mp h
        by_cases hbe : b ∈ e
        · exact mem_union.mpr (.inr hbe)
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbx,hbe⟩,(mem_ng ..).mp hby⟩))
      have hcode : B < #(ng G x ∩ ng G y) := (mem_filter.mp hy).2.2.2
      have := (card_le_card sub).trans (card_union_le ..)
      omega
    have small (b) (hb : b ∈ v) : #(w.filter (fun y => G.Adj y b)) ≤ 2*C := by
      obtain ⟨hbx,hbe⟩ := mem_sdiff.mp hb
      have hne : a ≠ b := fun h => hbe (mem_insert.mpr (.inl h.symm))
      have hn : ¬S G Z k D q a b := fun h => hbe (mem_insert_of_mem (mem_filter.mpr ⟨hbx,h⟩))
      refine (card_le_card ?_).trans (cap.both a b hne hn)
      intro y hy
      obtain ⟨hyw,hyb⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_ng ..).mpr hyb.symm,(mem_filter.mp hyw).2.2.1⟩
    have h := cap_sum large
    rw [swap_filter w v G.Adj] at h
    exact h.trans (sum_cap small)
  have hC := cap.pos
  have hv : #v ≤ D := (card_le_card sdiff_subset).trans (cap.degree x)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2*C from by omega)
  change m * #w * _ ≤ _
  rw [show m * #w * (2*C) = #w * (2*m*C) by ring]
  exact count.trans (Nat.mul_le_mul_right _ hv)

lemma Caps.pair (cap : Caps G Z k D q C) (hb : 2*m*C+C+1 ≤ B) (a : V) :
    m * #((ng G a ×ˢ ng G a).filter (fun z => (rules G Z k D q B).bad z.1 a z.2)) ≤ D ^ 2 := by
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul_right D (cap.degree a))
  refine count_fibers_mul Prod.fst (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1) ?_
  intro x hx
  refine (Nat.mul_le_mul_left m (card_le_card_of_injOn Prod.snd ?_ ?_)).trans
    (cap.bad_fiber hb x a ((mem_ng ..).mp hx))
  · intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨h,b⟩ := mem_filter.mp h
    rw [← e]
    exact mem_filter.mpr ⟨(mem_product.mp h).2,b⟩
  · intro z hz z' hz' e
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm) e

/-- Apart from the diagonal and the thin set, for each length we only
exclude a step if the used connection is infrequent. -/
lemma Caps.avoid (cap : Caps G Z k D q C) (hq : q = 2*m*(k+1))
    (hd : 2*m*(C+1) ≤ D) (x a : V) :
    m * #((ng G a).filter ((rules G Z k D q B).ban x a)) ≤ D := by
  let r := rules G Z k D q B
  let b := (ng G a).filter (fun y => x ≠ a ∧ S G Z k D q x y)
  have hb : #b ≤ C := by
    by_cases he : x = a
    · simp [b,he]
    simpa only [b,Ne,he,not_false_eq_true,true_and] using cap.thin x a he
  let f := (ng G a).filter fun y => ∃ t ≤ k, Rich G Z t x y ∧ ¬Active G Z D q t a x
  have hf : 2*m*#f ≤ D := by
    let U (t : ℕ) := (ng G a).filter fun y => Rich G Z t y x ∧ ¬Active G Z D q t a x
    have h (t : ℕ) (_ : t ∈ range (k+1)) : q * #(U t) ≤ D := by
      by_cases ha : Active G Z D q t a x
      · simp [U,ha]
      simpa only [U,ha,not_false_eq_true,and_true] using (lt_of_not_ge ha).le
    have cov (y : V) (hy : y ∈ f) : ∃ t ∈ range (k+1), y ∈ U t := by
      obtain ⟨hy,t,ht,hr,ha⟩ := mem_filter.mp hy
      exact ⟨t,mem_range.mpr (by omega),mem_filter.mpr ⟨hy,hr.symm,ha⟩⟩
    have hh := count_cover_mul U cov h
    rw [card_range, hq, mul_right_comm] at hh
    exact Nat.le_of_mul_le_mul_right (hh.trans_eq (Nat.mul_comm _ _)) (by omega)
  have sub : (ng G a).filter (r.ban x a) ⊆ insert x b ∪ f := by
    intro y hy
    obtain ⟨hy,(he|h)|h⟩ := mem_filter.mp hy
    · exact mem_union.mpr (.inl (mem_insert.mpr (.inl he)))
    · exact mem_union.mpr (.inl (mem_insert_of_mem (mem_filter.mpr ⟨hy,h⟩)))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,h⟩))
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_insert_le ..).trans (Nat.add_le_add_right hb 1)) _))
  refine (Nat.mul_le_mul_left m h).trans ?_
  rw [mul_add]
  rw [mul_assoc] at hd hf
  omega

/-- Choose all the policy parameters before seeing the graph. -/
theorem choose_policy (Z k h m : ℕ) (hk : 1 ≤ k) (hm : 0 < m) :
    ∃ q C B D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ),
      D₀ ≤ D → (∀ x, #(ng G x) ≤ D) → ¬HasGrid G Z k h →
      Caps G Z k D q C ∧ Mild G D m (rules G Z k D q B) := by
  let q := 2*m*(k+1)
  obtain ⟨c,hc,th⟩ := few_active (4*q) h (by unfold q; positivity)
  let C := c + 4*q*(Z+2)
  let B := 2*m*C+C+1
  let D₀ := C + 2*m*(C+1)+4*q + q*(Z+2)+1
  refine ⟨q,C,B,D₀,?_⟩
  intro V _ G D hd hD hng
  unfold D₀ at hd
  have hcap : Caps G Z k D q C := by
    refine ⟨hD,by unfold C; omega,by omega,?_,?_⟩
    · intro a b hab
      exact (th G (by unfold C at hd; omega) hD hng a b hab).trans (Nat.le_add_right _ _)
    · intro a b hn
      exact (active_down hk (by omega) hD hn).trans (Nat.le_add_left _ _)
  exact ⟨hcap,hcap.pair le_rfl,hcap.avoid rfl (by omega)⟩

end Safe
end
end Erdos571
