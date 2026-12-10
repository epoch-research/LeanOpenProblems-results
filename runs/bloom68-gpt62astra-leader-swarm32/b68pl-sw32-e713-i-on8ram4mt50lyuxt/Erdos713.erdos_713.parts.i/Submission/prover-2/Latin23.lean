import FormalConjecturesUtil

/-! # Hamming estimates and a finite-group involution test for Latin stability -/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X]

/-- Count the indices satisfying a predicate, with a uniform decidability instance. -/
def cnt (p : X → Prop) : ℕ := (univ.filter p).card

/-- Cardinality of a predicate is invariant under change of variable by a permutation. -/
lemma count_perm (e : Equiv.Perm X) (p : X → Prop) : cnt (fun x => p (e x)) = cnt p := by
  exact card_bij (fun x _ => e x) (by simp) (fun i _ j _ h => e.injective h)
    (fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩)

/-- Cardinality union bound. -/
lemma count_or_le (p q : X → Prop) :
    cnt (fun x => p x ∨ q x) ≤ cnt p + cnt q := by
  unfold cnt
  apply le_trans _ (card_union_le _ _)
  apply card_le_card; intro x; simp

lemma count_not_add (p : X → Prop) : cnt (fun x => ¬ p x) + cnt p = card X := by
  unfold cnt
  calc _ = #(({x | p x} : Finset X)ᶜ) + #{x | p x} := by congr 1; congr; ext; simp
       _ = _ := by rw [card_compl]; exact Nat.sub_add_cancel (card_le_univ _)

lemma exists_pred_of_count_not_lt (p : X → Prop) (h : cnt (fun x => ¬p x) < card X) : ∃ i, p i := by
  by_contra! hp; simp [cnt,hp] at h

/-- Hamming distance on the permutation group. -/
def hd (a b : Equiv.Perm X) : ℕ := cnt (fun x => a x ≠ b x)

@[simp] lemma hd_self (a : Equiv.Perm X) : hd a a = 0 := by simp [hd,cnt]
lemma hd_symm (a b : Equiv.Perm X) : hd a b = hd b a := by simp [hd,cnt, ne_comm]
lemma hd_tri (a b c : Equiv.Perm X) : hd a c ≤ hd a b + hd b c :=
  by
    calc _ ≤ cnt (fun x => a x ≠ b x ∨ b x ≠ c x) := by apply card_le_card; intro x; simp; grind
         _ ≤ _ := count_or_le _ _
lemma hd_le_card (a b : Equiv.Perm X) : hd a b ≤ card X := card_le_univ _
@[simp] lemma hd_mul_left (a b c : Equiv.Perm X) : hd (c*a) (c*b) = hd a b := by
  simp [hd,cnt, Equiv.Perm.mul_apply]
@[simp] lemma hd_mul_right (a b c : Equiv.Perm X) : hd (a*c) (b*c) = hd a b :=
  count_perm c (fun x => a x ≠ b x)
lemma hd_mul_mul (a b c d : Equiv.Perm X) : hd (a*b) (c*d) ≤ hd a c + hd b d := by
  simpa using hd_tri (a*b) (c*b) (c*d)
@[simp] lemma hd_inv_inv (a b : Equiv.Perm X) : hd a⁻¹ b⁻¹ = hd a b := by
  calc hd a⁻¹ b⁻¹ = hd ((a*a⁻¹)*b) ((a*b⁻¹)*b) := by rw [hd_mul_right, hd_mul_left]
       _ = _ := by simp [mul_assoc, hd_symm]

/-- If at most one quarter (strictly) of a finite group's elements fail `x*x=1`,
then its order is a power of two. Use four translates of the exceptional set:
find `g,ga,gb,gab` all involutions and deduce `ab=ba` by conjugation. -/
theorem card_pow_two_of_many_involutions {G : Type*} [Fintype G] [Group G]
    (hm : 3 * card G < 4 * cnt (fun x:G => x*x=1)) : ∃ k : ℕ, card G = 2^k := by
  let bad (a : G) : Finset G := @filter _ (fun x:G => (x*a)*(x*a) ≠ 1) (fun _ => Classical.propDecidable _) univ
  have hbad (a:G) : #(bad a) = cnt (fun x:G => x*x≠1) :=
    count_perm (Equiv.mulRight a) (fun x => x*x ≠ 1)
  have ht : 4 * cnt (fun x:G => x*x≠1) < card G := by
    have := count_not_add (fun x : G => x*x=1)
    change 4 * cnt (fun (x:G) => ¬x*x=1) < _; omega
  have hall (a b:G) : ∃ g : G, g*g=1 ∧ (g*a)*(g*a)=1 ∧ (g*b)*(g*b)=1 ∧
      (g*(a*b))*(g*(a*b))=1 := by
    let B := bad 1 ∪ bad a ∪ bad b ∪ bad (a*b)
    have h : #B < #(@univ G _) := by
      have h1 := card_union_le (bad 1) (bad a)
      have h2 := card_union_le (bad 1 ∪ bad a) (bad b)
      have h3 := card_union_le (bad 1 ∪ bad a ∪ bad b) (bad (a*b))
      simp only [hbad] at h1 h2 h3
      dsimp [B]; omega
    obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨g, by simpa [B,bad,not_or, and_assoc] using hg⟩
  have hconj (x g : G) (h : (g*x)*(g*x)=1) : g*x*g = x⁻¹ := by
    simpa [mul_assoc] using (eq_inv_of_mul_eq_one_left (a:=g*x*g) (b:=x) (by simpa [mul_assoc] using h))
  have comm (a b:G) : a*b=b*a := by
    obtain ⟨g,hg,ha,hb,hab⟩ := hall a b
    apply inv_injective
    calc (a*b)⁻¹ = g*(a*b)*g := (hconj (a*b) g hab).symm
         _ = (g*a*g)*(g*b*g) := by simp [mul_assoc, ← mul_assoc g g, hg]
         _ = (b*a)⁻¹ := by rw [hconj a g ha, hconj b g hb, mul_inv_rev]
  have hp : IsPGroup 2 G := by
    rw [isPGroup_iff_pow_pow_eq_one]; intro a; use 1
    obtain ⟨g,hg,ha,-⟩ := hall a a
    have h : (g*a)*(g*a)=(g*g)*(a*a) := by simp only [mul_assoc]; rw [← mul_assoc a g, comm a g, mul_assoc]
    simpa [pow_two, hg, h] using ha
  simpa only [Nat.card_eq_fintype_card] using hp.exists_card_eq
end Erdos713.Latin
end

/- # Canonical finite group from a gap-separated approximate set of permutations -/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X]

/-- A finite set of permutations with an exact gap between `4t` and `60t`, symmetric
and approximately multiplicatively closed at scale `4t`. -/
structure GapNet (X : Type*) [Fintype X] (t : ℕ) where
  carrier : Finset (Equiv.Perm X)
  ident : 1 ∈ carrier
  inverse : ∀ x ∈ carrier, x⁻¹ ∈ carrier
  product : ∀ x ∈ carrier, ∀ y ∈ carrier, ∃ z ∈ carrier, hd z (x*y) ≤ 4*t
  gap : ∀ x ∈ carrier, ∀ y ∈ carrier, hd x y ≤ 60*t → hd x y ≤ 4*t

namespace GapNet
variable {t : ℕ} (A : GapNet X t)

def eqv : Setoid A.carrier where
  r x y := hd (x:Equiv.Perm X) y ≤ 4*t
  iseqv := {
    refl := by intro a; simp
    symm := by intro a b h; rwa [hd_symm]
    trans := by
      intro a b c h1 h2
      apply A.gap _ a.2 _ c.2
      have hu := hd_tri (a:Equiv.Perm X) b c
      omega
  }

def Cls := Quotient A.eqv
instance : Fintype A.Cls := Fintype.ofFinite (Quotient A.eqv)

def clsOf (x : A.carrier) : A.Cls := Quotient.mk A.eqv x

def rep' (g : A.Cls) : A.carrier := (g : Quotient A.eqv).out
def rep (g : A.Cls) : Equiv.Perm X := A.rep' g
lemma mem_rep (g : A.Cls) : A.rep g ∈ A.carrier := (A.rep' g).2
@[simp] lemma mk_rep' (g : A.Cls) : A.clsOf (A.rep' g) = g := Quotient.out_eq _
lemma hd_mk_rep (x : A.carrier) : hd (A.rep (A.clsOf x)) x ≤ 4*t :=
  Quotient.exact (s:=A.eqv) (Quotient.out_eq _)
lemma eq_of_hd (g h : A.Cls) (hh : hd (A.rep g) (A.rep h) ≤ 60*t) : g = h := by
  rw [← A.mk_rep' g, ← A.mk_rep' h]
  exact Quotient.sound (s:=A.eqv) (A.gap _ (A.mem_rep _) _ (A.mem_rep _) hh)
lemma hd_of_mk_eq (a b : A.carrier) (h : A.clsOf a = A.clsOf b) : hd a.val b.val ≤ 4*t := Quotient.exact (s:=A.eqv) h

instance : One A.Cls := ⟨A.clsOf ⟨1, A.ident⟩⟩
instance : Inv A.Cls := ⟨fun g => A.clsOf ⟨(A.rep g)⁻¹,A.inverse _ (A.mem_rep _)⟩⟩
private def prod (g h : A.Cls) : A.carrier :=
  let H := A.product _ (A.mem_rep g) _ (A.mem_rep h)
  ⟨H.choose, H.choose_spec.1⟩
instance : Mul A.Cls := ⟨fun g h => A.clsOf (A.prod g h)⟩
lemma hd_one : hd (A.rep 1) 1 ≤ 4*t := A.hd_mk_rep _
lemma hd_inv (g : A.Cls) : hd (A.rep g⁻¹) (A.rep g)⁻¹ ≤ 4*t := A.hd_mk_rep _
lemma hd_mul (g h : A.Cls) : hd (A.rep (g*h)) ((A.rep g)*(A.rep h)) ≤ 8*t := by
  have ha := A.hd_mk_rep (A.prod g h)
  have hb := (A.product _ (A.mem_rep g) _ (A.mem_rep h)).choose_spec.2
  change hd (A.prod g h).val _ ≤ _ at hb
  change hd (A.rep (g*h)) _ ≤ _ at ha
  have hc := hd_tri (A.rep (g*h)) (A.prod g h).val ((A.rep g)*(A.rep h))
  omega

instance : Group A.Cls := Group.ofLeftAxioms (by
  intro g h k; apply A.eq_of_hd
  let a := A.rep g; let b := A.rep h; let c := A.rep k
  have h1 : hd (A.rep (g*h*k)) (A.rep (g*h)*c) ≤ 8*t := A.hd_mul _ _
  have h2 : hd (A.rep (g*h)*c) ((a*b)*c) ≤ 8*t := by simpa using A.hd_mul g h
  have h3 : hd (A.rep (g*(h*k))) (a*A.rep (h*k)) ≤ 8*t := A.hd_mul _ _
  have h4 : hd (a*A.rep (h*k)) ((a*b)*c) ≤ 8*t := by rw [mul_assoc, hd_mul_left]; exact A.hd_mul _ _
  have l := hd_tri (A.rep (g*h*k)) (A.rep (g*h)*c) ((a*b)*c)
  have r := hd_tri (A.rep (g*(h*k))) (a*A.rep (h*k)) ((a*b)*c)
  have all := hd_tri (A.rep (g*h*k)) ((a*b)*c) (A.rep (g*(h*k)))
  rw [hd_symm ((a*b)*c)] at all
  omega) (by
  intro g; apply A.eq_of_hd
  have hf := A.hd_mul 1 g
  have hp : hd (A.rep 1 * A.rep g) (A.rep g) ≤ 4*t := by
    simpa using (calc hd (A.rep 1 * A.rep g) (1 * A.rep g) = _ := hd_mul_right _ _ _
                      _ ≤ _ := A.hd_one)
  have := hd_tri (A.rep (1*g)) (A.rep 1 * A.rep g) (A.rep g); omega) (by
  intro g; apply A.eq_of_hd
  have hf := A.hd_mul g⁻¹ g
  have hp : hd (A.rep g⁻¹ * A.rep g) 1 ≤ 4*t := by
    simpa using (calc hd (A.rep g⁻¹ * A.rep g) ((A.rep g)⁻¹ * A.rep g) = _ := hd_mul_right _ _ _
                      _ ≤ _ := A.hd_inv g)
  have hu := hd_tri (A.rep (g⁻¹*g)) (A.rep g⁻¹ * A.rep g) 1
  have hv := hd_tri (A.rep (g⁻¹*g)) 1 (A.rep 1)
  rw [hd_symm 1] at hv
  have := A.hd_one; omega)

lemma mul_self_of_sq_near (a : A.carrier) (ha : hd (a.val * a.val) 1 ≤ t) : A.clsOf a * A.clsOf a = 1 := by
  let g := A.clsOf a
  apply A.eq_of_hd
  have ht' := A.hd_mk_rep a
  have hh := hd_mul_mul (A.rep g) (A.rep g) a.val a.val
  have hm := A.hd_mul g g
  have hu := hd_tri (A.rep (g*g)) (A.rep g*A.rep g) (a.val*a.val)
  have hv := hd_tri (A.rep (g*g)) (a.val*a.val) 1
  have hw := hd_tri (A.rep (g*g)) 1 (A.rep 1)
  rw [hd_symm 1] at hw
  have := A.hd_one
  change _ ≤ _ at ht'; change hd (A.rep g) a.val ≤ _ at ht'
  change hd (A.rep (g*g)) (A.rep 1) ≤ _
  omega
end GapNet
end Erdos713.Latin
end

/- # Extracting a power-of-two order from approximately invariant Latin rows -/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X]

lemma cnt_mono {p q : X → Prop} (h : ∀ x, p x → q x) : cnt p ≤ cnt q := by
  apply card_le_card; intro x hx; exact (mem_filter.mp hx).elim fun h1 h2 => mem_filter.mpr ⟨h1,h _ h2⟩

/-- `a` left-multiplies the list of rows according to some permutation, at all but `k`
indices, up to a Hamming error at most `k`. -/
def Acts (F : X → Equiv.Perm X) (a : Equiv.Perm X) (k : ℕ) : Prop :=
  ∃ s : Equiv.Perm X, cnt (fun i => k < hd (a * F i) (F (s i))) ≤ k

section Acts
variable {F : X → Equiv.Perm X} {a b : Equiv.Perm X} {k l : ℕ}
lemma Acts.inv (h : Acts F a k) : Acts F a⁻¹ k := by
  obtain ⟨s,hs⟩ := h; use s⁻¹
  calc _ = cnt (fun i => k < hd (a * F (s⁻¹ i)) (F i)) := by
            apply congrArg cnt; funext i; congr 1
            calc hd (a⁻¹ * F i) (F (s⁻¹ i)) = hd (a*(a⁻¹*F i)) (a*F (s⁻¹ i)) := (hd_mul_left _ _ _).symm
                 _ = _ := by simp [hd_symm]
       _ = _ := by simpa using count_perm s⁻¹ (fun j => k < hd (a*F j) (F (s j)))
       _ ≤ _ := hs
lemma Acts.mul (ha : Acts F a k) (hb : Acts F b l) : Acts F (a*b) (k+l) := by
  obtain ⟨s,hs⟩ := ha; obtain ⟨u,hu⟩ := hb; use s*u
  let P := fun i => k < hd (a*F (u i)) (F (s (u i)))
  let Q := fun i => l < hd (b*F i) (F (u i))
  have hh : cnt P ≤ k := (count_perm u _).le.trans hs
  calc _ ≤ cnt (fun i => P i ∨ Q i) := by
            apply cnt_mono; intro i h
            change k+l < hd ((a*b)*F i) (F (s (u i))) at h
            have hx := hd_tri (a*(b*F i)) (a*F (u i)) (F (s (u i)))
            rw [hd_mul_left, ← mul_assoc] at hx
            dsimp [P,Q]; omega
       _ ≤ cnt P + cnt Q := count_or_le _ _
       _ ≤ _ := Nat.add_le_add hh hu
end Acts

/-- A large family of good near-permutation rows which are approximately involutive;
their left multiplication almost permutes all rows. -/
structure GoodRows (X : Type*) [Fintype X] (t : ℕ) where
  row : X → Equiv.Perm X
  I : Finset X
  large : cnt (fun i => i ∉ I) ≤ t
  small : 100*t < card X
  separated : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → card X ≤ hd (row i) (row j) + 2*t
  act : ∀ i ∈ I, Acts row (row i) t
  invs : ∀ i ∈ I, hd (row i * row i) 1 ≤ t
  ident : ∃ j ∈ I, row j = 1
namespace GoodRows
variable {t : ℕ} (R : GoodRows X t)

def diffs : Finset (Equiv.Perm X) := (R.I ×ˢ R.I).image fun (i,j) => R.row i * (R.row j)⁻¹
lemma mem_diffs {x} : x ∈ R.diffs ↔ ∃ i∈R.I, ∃ j∈R.I, R.row i * (R.row j)⁻¹ = x := by
  simp [diffs]; grind
lemma acts_diffs {x} (hx : x ∈ R.diffs) : Acts R.row x (2*t) := by
  obtain ⟨i,hi,j,hj,rfl⟩ := R.mem_diffs.mp hx
  simpa only [two_mul] using (R.act _ hi).mul (R.act _ hj).inv
lemma row_diffs {i} (hi : i∈R.I) : R.row i ∈ R.diffs := by
  obtain ⟨j,hj,h⟩ := R.ident; exact R.mem_diffs.mpr ⟨i,hi,j,hj,by simp [h]⟩
lemma one_diff : 1 ∈ R.diffs := by obtain ⟨j,hj,h⟩ := R.ident; exact R.mem_diffs.mpr ⟨j,hj,j,hj,by simp⟩
lemma inv_diff {x} (hx : x∈R.diffs) : x⁻¹ ∈ R.diffs := by
  obtain ⟨i,hi,j,hj,rfl⟩ := R.mem_diffs.mp hx; exact R.mem_diffs.mpr ⟨j,hj,i,hi,by simp⟩

lemma net_diff {x y} (hx : x∈R.diffs) (hy : y∈R.diffs) : ∃ z∈R.diffs, hd z (x*y) ≤ 4*t := by
  have hxy : Acts R.row (x*y) (4*t) := by simpa only [show 4*t = 2*t + 2*t by omega] using (R.acts_diffs hx).mul (R.acts_diffs hy)
  obtain ⟨s,hs⟩ := hxy
  let P := fun j => 4*t < hd ((x*y)*R.row j) (R.row (s j))
  let Q := fun j => j∉R.I
  let B := fun j => P j ∨ Q j ∨ Q (s j)
  have hB : cnt B ≤ 6*t := by
    have h1 := count_or_le P (fun j => Q j ∨ Q (s j))
    have h2 := count_or_le Q (fun j => Q (s j))
    rw [count_perm s Q] at h2
    change cnt P ≤ 4*t at hs
    have hh : cnt Q ≤ t := R.large
    dsimp [B]; omega
  have hsm := R.small
  have hex : ∃ j, ¬ B j := by
    apply exists_pred_of_count_not_lt
    simpa [Classical.not_not] using (show cnt B < card X by omega)
  obtain ⟨j,hj⟩ := hex
  simp only [B,P,Q,not_or,not_lt,not_not] at hj
  refine ⟨R.row (s j)*(R.row j)⁻¹, R.mem_diffs.mpr ⟨s j,hj.2.2,j,hj.2.1,rfl⟩, ?_⟩
  calc _ = hd ((R.row (s j)*(R.row j)⁻¹)*R.row j) ((x*y)*R.row j) := (hd_mul_right _ _ _).symm
       _ = _ := by simp [mul_assoc, hd_symm]
       _ ≤ _ := hj.1

lemma gap_diff {x y} (hx : x∈R.diffs) (hy : y∈R.diffs) (hh : hd x y ≤ 60*t) : hd x y ≤ 4*t := by
  obtain ⟨s,hs⟩ := R.acts_diffs hx
  obtain ⟨u,hu⟩ := R.acts_diffs hy
  let P := fun j => 2*t < hd (x * R.row j) (R.row (s j))
  let Q := fun j => 2*t < hd (y * R.row j) (R.row (u j))
  let B := fun j => (P j ∨ Q j) ∨ (s j ∉ R.I ∨ u j ∉ R.I)
  have hB : cnt B ≤ 6*t := by
    have h1 := count_or_le (fun j => P j ∨ Q j) (fun j => s j ∉ R.I ∨ u j ∉ R.I)
    have h2 := count_or_le P Q
    have h3 := count_or_le (fun j => s j ∉ R.I) (fun j => u j ∉ R.I)
    rw [count_perm s (fun j => j∉R.I), count_perm u (fun j => j∉R.I)] at h3
    change cnt P ≤ 2*t at hs; change cnt Q ≤ 2*t at hu
    have hh' := R.large
    dsimp [B]; omega
  have hsm := R.small
  have hex : ∃ j, ¬ B j := by
    apply exists_pred_of_count_not_lt
    simpa [Classical.not_not] using (show cnt B < card X by omega)
  obtain ⟨j,hj⟩ := hex
  simp only [B,P,Q,not_or,not_lt,not_not] at hj
  have h₁ := hd_tri (R.row (s j)) (x*R.row j) (y*R.row j)
  rw [hd_mul_right, hd_symm (R.row (s j)) (x*_)] at h₁
  have h₂ := hd_tri (R.row (s j)) (y*R.row j) (R.row (u j))
  by_cases heq : s j = u j
  · rw [heq] at hj
    have h₃ := hd_tri (x * R.row j) (R.row (u j)) (y * R.row j)
    rw [hd_mul_right, hd_symm (R.row (u j)) (y*_)] at h₃; omega
  · have := R.separated (s j) hj.2.1 (u j) hj.2.2 heq; omega

def net : GapNet X t := ⟨R.diffs,R.one_diff,fun _ => R.inv_diff,fun _ hx _ => R.net_diff hx,fun _ hx _ => R.gap_diff hx⟩
end GoodRows
end Erdos713.Latin
end

/- # Approximate Latin row groups have order near a power of two -/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X] {t : ℕ} (R : GoodRows X t)
namespace GoodRows
private lemma inj_row : Function.Injective (fun z:R.I => R.net.clsOf ⟨R.row z.val,R.row_diffs z.2⟩) := by
  intro z w h
  apply Subtype.ext
  by_contra hne
  have h1 := R.separated _ z.2 _ w.2 hne
  have h2 := R.net.hd_of_mk_eq ⟨R.row _, R.row_diffs z.2⟩ ⟨R.row _, R.row_diffs w.2⟩ h
  dsimp only at h2
  have h3 := R.small; omega

lemma lower_net : card X ≤ cnt (fun q : R.net.Cls => q*q=1) + t := by
  have he : #R.I ≤ cnt (fun q:R.net.Cls => q*q=1) := by
    rw [← Fintype.card_coe (s:=R.I)]
    let S : Finset R.net.Cls := univ.filter fun q => q*q=1
    have e (z:R.I) : R.net.clsOf ⟨R.row z.val,R.row_diffs z.2⟩ ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact R.net.mul_self_of_sq_near _ (R.invs _ z.2)
    let f (z:R.I) : S := ⟨_,e z⟩
    have hi : Function.Injective f := fun x y h => R.inj_row (congrArg Subtype.val h)
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe (s:=S)] at h
    convert h using 2; congr 1
  have hh := count_not_add (fun z => z∈R.I)
  have hlarge := R.large
  have hc : cnt (fun z=> z∈R.I) = #R.I := by simp [cnt]
  omega

lemma upper_net : (card X - 2*t) * card R.net.Cls ≤ card X * card X := by
  let r := fun (q:R.net.Cls) (p:X×X) => hd (R.net.rep q * R.row p.1) (R.row p.2) ≤ 2*t
  have hup (p:X×X) : #(univ.bipartiteBelow r p) ≤ 1 := by
    rw [card_le_one]; intro a ha b hb
    have h1 := (mem_bipartiteBelow _).mp ha |>.2
    have h2 := (mem_bipartiteBelow _).mp hb |>.2
    dsimp [r] at h1 h2
    have h := hd_tri (R.net.rep a * R.row p.1) (R.row p.2) (R.net.rep b * R.row p.1)
    rw [hd_mul_right, hd_symm (R.row p.2)] at h
    apply R.net.eq_of_hd; omega
  have hlo (q:R.net.Cls) : card X - 2*t ≤ #(univ.bipartiteAbove r q) := by
    obtain ⟨s,hs⟩ := R.acts_diffs (R.net.mem_rep q)
    let P := fun j => hd (R.net.rep q * R.row j) (R.row (s j)) ≤ 2*t
    have hgood : card X - 2*t ≤ cnt P := by
      have hcnt := count_not_add P
      dsimp [P] at hcnt
      simp only [not_le] at hcnt
      dsimp [P]; omega
    have hmap : (univ.filter P).image (fun j => (j,s j)) ⊆ univ.bipartiteAbove r q := by
      intro p hp; obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact (mem_bipartiteAbove _).mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have h := card_le_card hmap
    rw [card_image_of_injective _ (fun x y h => congrArg Prod.fst h)] at h
    apply hgood.trans
    unfold cnt
    convert h using 2 <;> ext <;> simp
  calc (card X - 2*t) * card R.net.Cls = ∑ _q : R.net.Cls, (card X - 2*t) := by simp [mul_comm]
       _ ≤ ∑ q : R.net.Cls, #(univ.bipartiteAbove r q) := sum_le_sum (fun q _ => hlo q)
       _ = ∑ p : X×X, #(univ.bipartiteBelow r p) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
       _ ≤ ∑ _p : X×X, 1 := sum_le_sum (fun p _ => hup p)
       _ = _ := by simp

include R in
/-- The number of rows differs by at most a few percent from a power of two. Only the
explicit scale `t` of the input errors is used; the estimate tends to equality as
`t/N` tends to zero. -/
theorem near_power_two : ∃ k : ℕ, card X ≤ 2^k + t ∧ (card X - 2*t) * 2^k ≤ (card X)^2 := by
  let q := card R.net.Cls
  let n := card X
  let a := cnt (fun q:R.net.Cls => q*q=1)
  have hh : n ≤ a+t := R.lower_net
  have hu : (n-2*t)*q ≤ n*n := R.upper_net
  have hs : 100*t < n := R.small
  have hm : 3*q < 4*a := by
    by_contra! hf
    have hp : n - 2*t + 2*t = n := by omega
    have hl : 4*n ≤ 3*q+4*t := by omega
    have hl' := Nat.mul_le_mul_left (n-2*t) hl
    have eqN := congrArg (fun z:ℕ => z*n) hp
    have hf' := Nat.mul_le_mul_right (4*t) (Nat.sub_le n (2*t))
    have hs' : (16*t)*n < n*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith
  obtain ⟨k,hk⟩ := card_pow_two_of_many_involutions hm
  refine ⟨k,?_,?_⟩
  · rw [← hk]; exact hh.trans (Nat.add_le_add_right (card_le_univ _) _)
  · rw [← hk, pow_two]; exact hu
end GoodRows
end Erdos713.Latin
end

/- # From near-commuting normalized rows to a base point with near-closed products -/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X]

def flag (p : Prop) : ℕ := if p then 1 else 0
lemma cnt_sum (p : X → Prop) : cnt p = ∑ x, flag (p x) := by unfold cnt flag; rw [card_filter]
lemma hd_sum (a b : Equiv.Perm X) : hd a b = ∑ x, flag (a x ≠ b x) := cnt_sum _

/-- Permutation closure candidates at base point `x` when the approximate column
bijection is `P x` and the normalized rows are `F`. -/
def turn (F P : X → Equiv.Perm X) (x i : X) := (P x)⁻¹*(F i*P x)
omit [Fintype X] in
@[simp] lemma turn_eq (F P : X → Equiv.Perm X) (x i j : X) : P x (turn F P x i j) = F i (P x j) := by simp [turn]

private lemma sum4 {Y : Type*} [Fintype Y]
    (A : X → Y → ℕ) (B : Y → Y → X → ℕ) (s : X → Y → Equiv.Perm Y) (F : Y → Equiv.Perm X) :
    (∑ x, ∑ i, ∑ j, ∑ l, (A x l + A x j + A x (s x i j) + B j l x + B i l (F j x) + B (s x i j) l x))
    = 3 * card Y ^ 2 * (∑ x, ∑ i, A x i) + 3 * card Y * (∑ i, ∑ l, ∑ x, B i l x) := by
  let n := card Y
  have a1 : (∑ x, ∑ _i:Y, ∑ _j:Y, ∑ l, A x l) = n^2*(∑ x,∑ l, A x l) := by
    simp [n, ← mul_sum, pow_two, mul_assoc]
  have a2 : (∑ x, ∑ _i:Y, ∑ j, ∑ _l:Y, A x j) = n^2*(∑ x,∑ j, A x j) := by
    simp [n, ← mul_sum, pow_two, mul_assoc]
  have a3 : (∑ x, ∑ i, ∑ j, ∑ _l:Y, A x (s x i j)) = n^2*(∑ x,∑ j,A x j) := by
    have h (x) (i:Y) : (∑ j, A x (s x i j)) = ∑ j,A x j := Equiv.sum_comp _ _
    simp only [sum_const,card_univ,nsmul_eq_mul, ← mul_sum,h]
    simp [n, pow_two, mul_assoc]
  have b1 : (∑ x, ∑ _i:Y, ∑ j, ∑ l, B j l x) = n*(∑ j, ∑ l, ∑ x,B j l x) := by
    simp only [sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
    congr 1; rw [sum_comm]; congr; ext j; rw [sum_comm]
  have b2 : (∑ x, ∑ i, ∑ j, ∑ l, B i l (F j x)) = n*(∑ i, ∑ l, ∑ x, B i l x) := by
    rw [sum_comm]
    simp only [n,mul_sum]; apply Finset.sum_congr rfl; intro i hi
    rw [sum_comm]; calc _ = ∑ _j:Y, ∑ l, ∑ x, B i l x := by
                              apply Finset.sum_congr rfl; intro j _; rw [sum_comm]; apply Finset.sum_congr rfl; intro l _; exact Equiv.sum_comp _ _
                         _ = _ := by simp [mul_sum]
  have b3 : (∑ x, ∑ i, ∑ j, ∑ l, B (s x i j) l x) = n*(∑ i, ∑ l, ∑ x, B i l x) := by
    convert b1 using 1
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro i _
    exact Equiv.sum_comp (s x i) (fun j => ∑ l,B j l x)
  simp only [sum_add_distrib]; rw [a1,a2,a3,b1,b2,b3]; dsimp [n]; ring

/-- Total error of all proposed multiplication tables `turn F P x` in terms of column
errors and the total failure of commutation. This *averages over the base point*;
there need not be any particularly good prescribed chart coordinate. -/
theorem transport_bound (F P : X → Equiv.Perm X) :
    (∑ x, ∑ i, ∑ j, hd (F i * F j) (F (turn F P x i j))) ≤
    3 * card X ^ 2 * (∑ x, cnt fun i => F i x ≠ P x i) +
    3 * card X * (∑ i, ∑ l, hd (F i * F l) (F l * F i)) := by
  let A := fun x i => flag (F i x ≠ P x i)
  let B := fun i j x => flag (F i (F j x) ≠ F j (F i x))
  let s := turn F P
  have hp (x i j l : X) : flag (F i (F j (P x l)) ≠ F (s x i j) (P x l)) ≤
       A x l + A x j + A x (s x i j) + B j l x + B i l (F j x) + B (s x i j) l x := by
    by_cases e1 : F l x = P x l
    · by_cases e2 : F j x = P x j
      · by_cases e3 : F (s x i j) x = P x (s x i j)
        · by_cases e4 : F j (F l x) = F l (F j x)
          · by_cases e5 : F i (F l (F j x)) = F l (F i (F j x))
            · by_cases e6 : F (s x i j) (F l x) = F l (F (s x i j) x)
              · have h : F i (F j (P x l)) = F (s x i j) (P x l) := by
                  rw [← e1,e4,e5,e6,e3,e2]; simp [s]
                simp [h,flag]
              · simp [B,A,flag,e6]; split_ifs <;> omega
            · simp [B,A,flag,e5]; split_ifs <;> omega
          · simp [B,A,flag,e4]; split_ifs <;> omega
        · simp [B,A,flag,e3]; split_ifs <;> omega
      · simp [B,A,flag,e2]; split_ifs <;> omega
    · simp [B,A,flag,e1]; split_ifs <;> omega
  rw [show (∑ x, cnt fun i => F i x ≠ P x i) = ∑ x, ∑ i, A x i by simp [cnt_sum,A],
      show (∑ i,∑ l,hd (F i*F l) (F l*F i)) = ∑ i, ∑ l, ∑ x,B i l x by simp [hd_sum,B]]
  rw [← sum4 A B s F]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  rw [hd_sum, ← Equiv.sum_comp (P x) (fun l => flag ((F i*F j) l ≠ F (s x i j) l))]
  exact sum_le_sum fun l _ => hp x i j l

end Erdos713.Latin
end

/- # Power-of-two rigidity of an almost-Latin square with many intercalates

The rows `R` are permutations; the columns approximate permutations `P`.  If the
sum of the intercalate defects and the number of column mistakes times the order is
at most `t^3/20`, the order is within a controlled `O(t)` of a power of two.
-/
noncomputable section
open scoped Classical
open Finset Fintype
namespace Erdos713.Latin
variable {X : Type*} [Fintype X]

/-- Per-row-pair intercalate defect, equal to the number of non-fixed points of
`((R i)⁻¹ * R j)^2`. -/
def inter (R : X → Equiv.Perm X) (i j : X) := hd ((R i)⁻¹ * R j) ((R j)⁻¹ * R i)
def interTotal (R : X → Equiv.Perm X) := ∑ i, ∑ j, inter R i j
def colErr (R P : X → Equiv.Perm X) := ∑ x, cnt fun i => R i x ≠ P x i
def rowErr (R P : X → Equiv.Perm X) (i : X) := cnt fun x => R i x ≠ P x i
lemma inter_eq_square (R : X → Equiv.Perm X) (i j : X) :
    inter R i j = hd (((R i)⁻¹ * R j)^2) 1 := by
  unfold inter; rw [pow_two, ← hd_mul_right _ _ ((R i)⁻¹*R j)]
  simp [mul_assoc]
lemma row_col (R P : X → Equiv.Perm X) : ∑ i, rowErr R P i = colErr R P := by
  simp only [rowErr, colErr, cnt_sum]; rw [sum_comm]
private lemma below_avg [Nonempty X] (f : X → ℕ) : ∃ i, card X * f i ≤ ∑ j, f j := by
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (s:=univ) (f:=fun i => card X * f i) (g:=fun _ => ∑ j,f j) univ_nonempty (by simp [← mul_sum]); exact ⟨i,hi⟩
private lemma markov (f : X → ℕ) (k : ℕ) : cnt (fun i => k < f i) * k ≤ ∑ i,f i := by
  rw [cnt_sum,sum_mul]; apply sum_le_sum; intro i _; simp only [flag]; split_ifs <;> omega

/-- Good-column injectivity rephrased as separation of two low-error rows. -/
lemma sep_of_mismatch (F P : X → Equiv.Perm X) {i j : X} (hij : i ≠ j) :
    card X ≤ hd (F i) (F j) + (rowErr F P i + rowErr F P j) := by
  have h := count_not_add (fun x => F i x ≠ F j x)
  have he : cnt (fun x => ¬F i x ≠ F j x) ≤ rowErr F P i + rowErr F P j := by
    apply le_trans _ (count_or_le (fun x => F i x ≠ P x i) (fun x => F j x ≠ P x j))
    apply cnt_mono; intro x heq
    by_contra! hfalse
    apply hij; apply (P x).injective; simp only [not_not] at heq
    rw [← hfalse.1, ← hfalse.2]; exact heq
  unfold hd; omega

/-- The main fully quantitative intercalate-rigidity assertion. -/
theorem order_near_pow_of_inter (R P : X → Equiv.Perm X) {t : ℕ} (ht : 0<t)
    (hsmall : 100*t < card X)
    (herr : 20 * (interTotal R + card X * colErr R P) ≤ t^3) :
    ∃ k : ℕ, card X ≤ 2^k + t ∧ (card X - 2*t) * 2^k ≤ (card X)^2 := by
  let n := card X
  let u := interTotal R + n * colErr R P
  have hn : 0 < n := by dsimp [n]; omega
  have htN : t ≤ n := by dsimp [n]; omega
  have : Nonempty X := Fintype.card_pos_iff.mp hn
  obtain ⟨r0,hr0⟩ := below_avg (fun i => (∑ j, inter R i j) + n * rowErr R P i)
  rw [sum_add_distrib, ← mul_sum, row_col] at hr0
  change n*((∑ j,inter R r0 j)+n*rowErr R P r0) ≤ u at hr0
  let F := fun j => (R r0)⁻¹ * R j
  let C := fun x => (R r0)⁻¹ * P x
  have fid : F r0 = 1 := by simp [F]
  have ec (i x:X) : (F i x ≠ C x i) = (R i x ≠ P x i) := by simp [F,C]
  have hfe : colErr F C = colErr R P := by simp only [colErr, ec]
  have hfr (i:X) : rowErr F C i = rowErr R P i := by simp only [rowErr, ec]
  let e := fun i => hd (F i) (F i)⁻¹
  have he (i:X) : e i = inter R r0 i := by simp [F,inter,e]
  have ecross (i j:X) : hd ((F i)⁻¹ * F j) ((F j)⁻¹ * F i) = inter R i j := by simp [F,inter,mul_assoc]
  have hf (i j:X) : hd (F i*F j) (F j*F i) ≤ e i + inter R i j + e j := by
    have h1 := hd_tri (F i*F j) ((F i)⁻¹*F j) ((F j)⁻¹*F i)
    have h2 := hd_tri (F i*F j) ((F j)⁻¹*F i) (F j*F i)
    rw [hd_mul_right, ecross] at h1
    rw [hd_mul_right, hd_symm (F j)⁻¹] at h2
    dsimp [e]; omega
  have hsum : (∑ i, ∑ j,hd (F i * F j) (F j * F i)) ≤ 3*u := by
    calc _ ≤ ∑ i, ∑ j, (e i + inter R i j + e j) := sum_le_sum fun i _ => sum_le_sum fun j _ => hf i j
         _ = n * (∑ j, inter R r0 j) + interTotal R + n * (∑ j, inter R r0 j) := by
               simp [he,interTotal,n,sum_add_distrib, ← mul_sum]
         _ ≤ _ := by
               have hh := (Nat.mul_le_mul_left n (Nat.le_add_right (∑ j,inter R r0 j) (n*rowErr R P r0))).trans hr0
               have : interTotal R ≤ u := Nat.le_add_right _ _; omega
  have hnc : n * colErr F C ≤ u := by rw [hfe]; apply Nat.le_add_left
  have hT := transport_bound F C
  change _ ≤ 3*n^2*colErr F C + 3*n*(∑ i, ∑ j,hd (F i * F j) (F j * F i)) at hT
  have hT' : (∑ x,∑ i, ∑ j,hd (F i * F j) (F (turn F C x i j))) ≤ n*(12*u) := by
    nlinarith [Nat.mul_le_mul_left (3*n) hnc,Nat.mul_le_mul_left (3*n) hsum]
  obtain ⟨x0, hx⟩ := below_avg (fun x => ∑ i, ∑ j, hd (F i * F j) (F (turn F C x i j)))
  let s := turn F C x0
  let d := fun i j => hd (F i * F j) (F (s i j))
  have hact : (∑ i, ∑ j,d i j) ≤ 12*u := Nat.le_of_mul_le_mul_left (hx.trans hT') hn
  let score := fun i => t*rowErr F C i + t*e i + ∑ j,d i j
  have hek : t * (∑ i,e i) ≤ u := by
    simp_rw [he]; apply le_trans _ hr0; gcongr; exact Nat.le_add_right _ _
  have hck : t * colErr F C ≤ u := (Nat.mul_le_mul_right _ htN).trans hnc
  have hscore : (∑ i, score i) ≤ 14*u := by
    simp only [score, sum_add_distrib, ← mul_sum, row_col]; omega
  have hsmall' : 20*u ≤ t*t*t := by simpa [u,n,pow_succ,mul_assoc] using herr
  let I := univ.filter fun i => score i ≤ t*t
  have large : cnt (fun i => i∉I) ≤ t := by
    have hh := markov score (t*t)
    have hi : (fun i => i∉I) = (fun i => t*t < score i) := by funext i; simp [I]
    rw [hi]; apply Nat.le_of_mul_le_mul_right (c:=t*t) _ (by positivity)
    nlinarith [hh,hscore,hsmall']
  have hc_r0 : t * rowErr F C r0 ≤ t*t := by
    rw [hfr]
    have h0 : n*n*rowErr R P r0 ≤ u := by
      rw [mul_assoc]; exact (Nat.mul_le_mul_left n (Nat.le_add_left _ _)).trans hr0
    by_contra! hh
    have hr : t < rowErr R P r0 := by_contra <| fun h => (not_lt_of_ge (Nat.mul_le_mul_left _ (by omega : rowErr R P r0 ≤ t))) hh
    have hτ := Nat.pow_le_pow_left htN 2
    nlinarith [Nat.mul_le_mul_right (rowErr R P r0) hτ, Nat.mul_lt_mul_of_pos_left hr (show 0 < t*t by positivity)]
  have r0good : r0∈I := by simpa [I,score,e,d,s,fid,turn] using hc_r0
  have le_score {i} (hi:i∈I) : score i ≤ t*t := (mem_filter.mp hi).2
  have small_row {i} (hi:i∈I) : rowErr F C i ≤ t := by
    apply Nat.le_of_mul_le_mul_left (c:=t) _ ht; have hh := le_score hi; dsimp [score] at hh; omega
  have small_inv {i} (hi:i∈I) : e i ≤ t := by
    apply Nat.le_of_mul_le_mul_left (c:=t) _ ht; have hh := le_score hi; dsimp [score] at hh; omega
  let rows : GoodRows X t := {
    row := F
    I := I
    large := large
    small := hsmall
    separated := fun i hi j hj h => by have := sep_of_mismatch F C h; have h₁ := small_row hi; have h₂ := small_row hj; omega
    act := fun i hi => by
      use s i
      change cnt (fun j => t < d i j) ≤ t
      have hm := markov (d i) t
      have hh := le_score hi; dsimp [score] at hh
      apply Nat.le_of_mul_le_mul_right (c:=t) _ ht; omega
    invs := fun i hi => by
      calc hd (F i*F i) 1 = hd (F i) (F i)⁻¹ := by simpa using hd_mul_right (F i) (F i)⁻¹ (F i)
           _ ≤ _ := small_inv hi
    ident := ⟨r0,r0good,fid⟩
  }
  exact rows.near_power_two
end Erdos713.Latin
