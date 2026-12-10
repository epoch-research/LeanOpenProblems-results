import Submission.GateCount

/-! Unit-circle instantiation of three-row recovery. Tests are taken on the full complexified
plane; proper centers and partners use the real locus. -/
namespace Erdos104.GateCircle
open Finset GateCount
open scoped ComplexConjugate

section split
variable {K : Type*} [Field K]

def Inc (a x : K×K) := (x.1-a.1)*(x.2-a.2)=1
lemma inc_symm {u v : K×K} (h : Inc u v) : Inc v u := by unfold Inc at *; linear_combination h

def overZ (a : K×K) (z : K) : K×K := (z,a.2+(z-a.1)⁻¹)
lemma recover_z {a x : K×K} (ha : Inc a x) : x=overZ a x.1 := by
  refine Prod.ext ?_ ?_
  · rfl
  have h0 : x.1-a.1≠0 := left_ne_zero_of_mul_eq_one ha
  change x.2=a.2+_⁻¹
  field_simp [h0]; unfold Inc at ha; linear_combination ha
lemma alt_inc {a b x : K×K} (hb : Inc b x) : Inc a (a+b-x) := by
  change (a.1+b.1-x.1-a.1)*(a.2+b.2-x.2-a.2)=1
  unfold Inc at hb; linear_combination hb
lemma quad {a b x : K×K} (ha : Inc a x) (hb : Inc b x) :
    (a.2-b.2)*((x.1-a.1)*(x.1-b.1))=b.1-a.1 := by
  unfold Inc at *; linear_combination (x.1-a.1)*hb - (x.1-b.1)*ha

/-- The two centers-or-sites which may simultaneously see fixed distinct inputs over any
field consist of one known candidate and its reflection. -/
lemma either_alt {a b y x : K×K} (h : a≠b) (hya : Inc a y) (hyb : Inc b y)
    (hxa : Inc a x) (hxb : Inc b x) : x=y ∨ x=a+b-y := by
  have hc : a.2-b.2≠0 := by
    intro e; apply h
    have eq := quad hya hyb
    rw [e,zero_mul] at eq
    exact Prod.ext (sub_eq_zero.mp eq.symm).symm (sub_eq_zero.mp e)
  have he : (a.2-b.2)*((x.1-y.1)*(x.1+y.1-a.1-b.1))=0 := by linear_combination quad hxa hxb - quad hya hyb
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc) with e|e
  · left
    exact (recover_z hxa).trans <| (congrArg (overZ a) (sub_eq_zero.mp e)).trans (recover_z hya).symm
  · right
    have hb := alt_inc (a := a) hyb
    exact (recover_z hxa).trans <| (congrArg (overZ a) (show x.1=(a+b-y).1 by change x.1=a.1+b.1-y.1; linear_combination e)).trans (recover_z hb).symm

lemma pair_cover {a b : K×K} (h : a≠b) :
    ∃ D : Finset (K×K), D.card≤2 ∧ ∀ x, Inc a x → Inc b x → x∈D := by
  classical
  by_cases h' : ∃ x, Inc a x ∧ Inc b x
  · obtain ⟨y,hy,hz⟩ := h'
    exact ⟨{y,a+b-y},Finset.card_le_two,fun x h1 h2 ↦ by simpa using either_alt h hy hz h1 h2⟩
  · exact ⟨∅,by simp,fun x h1 h2 ↦ False.elim (h' ⟨x,h1,h2⟩)⟩
end split

def realPt (p : ℂ) : ℂ × ℂ := (p,conj p)
def starPt (x : ℂ × ℂ) : ℂ × ℂ := (conj x.2,conj x.1)

@[simp] lemma realPt_inj {p q : ℂ} : realPt p=realPt q ↔ p=q := ⟨congrArg Prod.fst, congrArg realPt⟩
@[simp] lemma inc_real (p q : ℂ) : Inc (realPt p) (realPt q) ↔ ‖q-p‖=1 := by
  change (q-p)*(conj q-conj p) = 1 ↔ ‖q-p‖=1
  rw [←map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_eq_one]
  constructor
  · intro h
    nlinarith only [h,norm_nonneg (q-p)]
  · intro h; simp [h]
lemma inc_star {c : ℂ} {x : ℂ × ℂ} (h : Inc x (realPt c)) : Inc (starPt x) (realPt c) := by
  have he := congrArg (starRingEnd ℂ) h
  simpa [starPt,realPt, Inc,mul_comm] using he

section count
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I : Type*}
noncomputable def choices (q s : I→ℂ) (i : I) : Finset ℂ := {q i,s i}

def Rel (c : ℂ) (x : ℂ × ℂ) := Inc (realPt c) x

private lemma mult (T : Finset I) (s : I→ℂ) (p : ℂ) {B : ℕ}
    (hs : ∀ x : ℂ, x≠p → (T.filter (fun i ↦ ‖x-s i‖=1)).card ≤ B) (c : ℂ) :
    (T.filter fun i ↦ s i=c).card ≤ B := by
  have H (x : ℂ) (hx : x≠p) (he : ‖x-c‖=1) : (T.filter fun i ↦ s i=c).card ≤ B := by
    refine (card_le_card (fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩)).trans (hs x hx)
    have hi := (mem_filter.mp hi).2
    simpa [hi] using he
  by_cases h : c+1=p
  · apply H (c-1) (by rw [←h]; exact fun e ↦ (by norm_num : (2:ℂ) ≠ 0) (by linear_combination -e)) (by simp)
  · exact H _ h (by simp)

private lemma injective_mult (T : Finset I) (q : I→ℂ) (hq : Set.InjOn q ↑T) (c : ℂ) :
    (T.filter fun i ↦ q i=c).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  exact hq (mem_filter.mp hi).1 (mem_filter.mp hj).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

private lemma hit_q_card (T : Finset I) (p : ℂ) (q : I→ℂ) (x : ℂ × ℂ) (hx : x≠realPt p)
    (h : Set.InjOn q ↑T) (hq : ∀ i∈T, ‖q i-p‖=1) :
    (T.filter fun i ↦ Rel (q i) x).card ≤ 2 := by
  obtain ⟨D,hD,h⟩ := pair_cover hx
  refine (card_le_card_of_injOn (fun i ↦ realPt (q i)) ?_ ?_).trans hD
  · intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact h _ (inc_symm hv) ((inc_real ..).mpr (hq i hi))
  · intro i hi j hj he
    exact (show Set.InjOn q ↑T from ‹Set.InjOn q ↑T›) (mem_filter.mp hi).1 (mem_filter.mp hj).1 (realPt_inj.mp he)

private lemma hit_s_card (T : Finset I) (p : ℂ) (s : I→ℂ) (x : ℂ × ℂ) (hx : x≠realPt p)
    {B : ℕ} (hs : ∀ x : ℂ, x≠p → (T.filter fun i ↦ ‖x-s i‖=1).card ≤ B) :
    (T.filter fun i ↦ Rel (s i) x).card ≤ 2*B := by
  by_cases HR : x=realPt x.1
  · have hv : x.1≠p := by intro e; exact hx (HR.trans (congrArg realPt e))
    have ht : (T.filter fun i ↦ Rel (s i) x) = (T.filter fun i ↦ ‖x.1-s i‖=1) := by
      ext i; simp only [mem_filter]
      apply and_congr_right'
      exact (iff_of_eq (congrArg (Rel (s i)) HR)).trans (inc_real ..)
    rw [ht]; have := hs _ hv; omega
  · have hne : x ≠ starPt x := by
      intro e
      apply HR
      refine Prod.ext rfl ?_
      exact (show x.2=(starPt x).2 from congrArg Prod.snd e)
    obtain ⟨D,hD,h⟩ := pair_cover hne
    calc
      _ ≤ (D.biUnion fun a ↦ T.filter (fun i ↦ s i=a.1)).card := by
        apply card_le_card
        intro i hi
        obtain ⟨hi,hv⟩ := mem_filter.mp hi
        exact mem_biUnion.mpr ⟨realPt (s i),h _ (inc_symm hv) (inc_star (inc_symm hv)),mem_filter.mpr ⟨hi,rfl⟩⟩
      _ ≤ ∑ _a∈D, B := card_biUnion_le.trans (sum_le_sum fun a _ ↦ mult T s p hs _)
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; gcongr

private lemma split_le (T : Finset I) (r h s : I → Prop) (e : ∀ i∈T, r i → h i ∨ s i) :
    (T.filter r).card ≤ (T.filter h).card+(T.filter s).card := by
  refine (card_le_card ?_).trans (card_union_le (T.filter h) (T.filter s))
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_union.mpr ((e i hi hc).imp (fun h ↦ mem_filter.mpr ⟨hi,h⟩) (fun h ↦ mem_filter.mpr ⟨hi,h⟩))

/-- Many ordered gates at a proper unit-circle star. The first center of each row `i` is the
actual center, all distinct and at distance one from `p`; `s` denotes the other center. The
only pollution parameter is `B`: the maximum count of alternatives on any unit circle centered
away from the owner. Any such gate admits NO additional point even in the split plane. -/
theorem real_gates (T : Finset I) (p : ℂ) (q s : I→ℂ) {B : ℕ}
    (hqi : Set.InjOn q ↑T) (hq : ∀ i∈T, ‖q i-p‖=1)
    (hs : ∀ x : ℂ, x≠p → (T.filter (fun i ↦ ‖x-s i‖=1)).card ≤ B) :
    T.card*(T.card-2*(1+B))*(T.card-(4*(1+B)+8*(2+2*B))) ≤
      (gates T (choices q s) Rel (realPt p)).card := by
  apply gates_card (l := 2) (r := 2) (m := 1+B) (o := 2+2*B)
  · intro a _; exact card_le_two
  · intro a b hab
    exact pair_cover (fun he ↦ hab (realPt_inj.mp he))
  · intro c
    have h1 := (split_le T (fun i ↦ c∈choices q s i) (fun i ↦ q i=c) (fun i ↦ s i=c) (by intro i _ h; simpa [choices,eq_comm] using h)).trans
      (Nat.add_le_add (injective_mult _ _ hqi c) (mult T s p hs c))
    convert h1 using 2
    · rfl
    · ext; simp
  · intro x hx
    apply (split_le T _ (fun i ↦ Rel (q i) x) (fun i ↦ Rel (s i) x) ?_).trans (Nat.add_le_add (hit_q_card _ _ _ _ hx hqi hq) (hit_s_card _ _ _ _ hx hs))
    rintro i _ ⟨c,hc,h⟩
    simp only [choices,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h

end count
end Erdos104.GateCircle
