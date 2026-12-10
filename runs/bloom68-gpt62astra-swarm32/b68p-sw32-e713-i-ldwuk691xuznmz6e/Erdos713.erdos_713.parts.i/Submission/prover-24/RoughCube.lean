import FormalConjecturesUtil

/-! Triple-path averaging in an incidence graph. Keeping the witness line as an explicit
row coordinate, we obtain one common frame supporting quadratically many proper rows, after
simultaneous clipping of all three pairs of axes and all three pairs of point coordinates. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Erdos713.RoughCube

abbrev Tri (α : Type*) := α × α × α

def cube {α : Type*} (s : Finset α) : Finset (Tri α) := s ×ˢ (s ×ˢ s)
@[simp] theorem card_cube {α : Type*} (s : Finset α) : #(cube s) = #s^3 := by
  simp only [cube,card_product]; ring
@[simp] theorem mem_cube {α : Type*} {s : Finset α} {a b c : α} :
    (a,b,c) ∈ cube s ↔ a∈s ∧ b∈s ∧ c∈s := by simp [cube]

def pairBad {α : Type*} (s : Finset α) (B : α → α → Prop) :=
  (s ×ˢ s).filter fun e ↦ B e.1 e.2

lemma mem_pairBad {α : Type*} {s : Finset α} {B : α → α → Prop} {w : α×α} :
    w∈pairBad s B ↔ w∈s×ˢs ∧ B w.1 w.2 := mem_filter

def tripleOK {α : Type*} (B : α → α → Prop) (t : Tri α) : Prop :=
    ¬B t.1 t.2.1 ∧ ¬B t.1 t.2.2 ∧ ¬B t.2.1 t.2.2

def goodCube {α : Type*} (s : Finset α) (B : α → α → Prop) := (cube s).filter (tripleOK B)

private lemma clip {α : Type*} (s : Finset α) (B : α → α → Prop) :
    #s^3 ≤ #(goodCube s B) + 3 * #s * #(pairBad s B) := by
  classical
  let T := s ×ˢ pairBad s B
  let f (t : Tri α) : Tri α := (t.2.1,t.1,t.2.2)
  let g (t : Tri α) : Tri α := (t.2.1,t.2.2,t.1)
  have hs : cube s ⊆ goodCube s B ∪ (T ∪ (T.image f ∪ T.image g)) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz⟩ := mem_cube.mp h
    by_cases xy : B x y
    · apply mem_union_right; apply mem_union_right; apply mem_union_right
      exact mem_image.mpr ⟨(z,x,y),mem_product.mpr ⟨hz,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy⟩⟩,rfl⟩
    by_cases xz : B x z
    · apply mem_union_right; apply mem_union_right; apply mem_union_left
      exact mem_image.mpr ⟨(y,x,z),mem_product.mpr ⟨hy,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,xz⟩⟩,rfl⟩
    by_cases yz : B y z
    · apply mem_union_right; apply mem_union_left
      exact mem_product.mpr ⟨hx,mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,yz⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨h,xy,xz,yz⟩)
  have he := (card_le_card hs).trans (card_union_le ..)
  have ht₁ := card_union_le T (T.image f ∪ T.image g)
  have ht₂ := card_union_le (T.image f) (T.image g)
  have htf : #(T.image f) ≤ #T := card_image_le
  have htg : #(T.image g) ≤ #T := card_image_le
  have hh : #T = #s * #(pairBad s B) := card_product ..
  rw [card_cube] at he
  rw [mul_assoc]; omega

private lemma fiber_ub {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β) {b : ℕ}
    (hm : ∀ x∈s, f x∈t) (hc : ∀ y∈t, #(s.filter (fun x ↦ f x = y)) ≤ b) : #s ≤ #t*b := by
  rw [card_eq_sum_card_fiberwise (f:=f) (s:=s) (t:=t) hm]; simpa using sum_le_sum hc

def localBad {α : Type*} (s : Finset α) (A : Finset (α×α)) := A.filter fun e ↦ e.1∈s ∧ e.2∈s

def mass {α β : Type*} (A : Finset (α×α)) (N : α → Finset β) := ∑ e ∈ A, #(N e.1 ∩ N e.2)

private lemma localBad_sum {α β : Type*} [Fintype β] (A : Finset (α×α)) (N : α → Finset β)
    (M : β → Finset α) (hn : ∀ u v, v∈N u ↔ u∈M v) :
    (∑ v, #(localBad (M v) A)) = mass A N := by
  let r (v : β) (e : α×α) := e.1∈M v ∧ e.2∈M v
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=A) r
  have hb (e : α×α) : univ.bipartiteBelow r e = N e.1 ∩ N e.2 := by
    ext v; simp [r,bipartiteBelow,hn]
  simpa only [hb,bipartiteAbove,localBad,r,mass] using he

private lemma bad_lift {α β : Type*} (s : Finset α) (W : Finset β) (A : Finset (β×β))
    (f : α → β) {k : ℕ} (hm : ∀ x ∈ s, f x ∈ W)
    (hk : ∀ y, #(s.filter (fun x ↦ f x=y)) ≤ k) :
    #(pairBad s (fun x y ↦ (f x, f y)∈A)) ≤ #(localBad W A)*k^2 := by
  let T := pairBad s (fun x y ↦ (f x, f y) ∈ A)
  let p (e : α×α) := (f e.1,f e.2)
  apply fiber_ub T (localBad W A) p
  · intro e he; obtain ⟨he,he'⟩ := mem_pairBad.mp he
    exact mem_filter.mpr ⟨he',hm _ (mem_product.mp he).1,hm _ (mem_product.mp he).2⟩
  · intro e _
    have hs : (T.filter fun x ↦ p x = e) ⊆ (s.filter (fun z ↦ f z=e.1)) ×ˢ (s.filter (fun z ↦ f z=e.2)) := by
      intro z hz
      obtain ⟨ht,hh⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_pairBad.mp ht).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst hh⟩,mem_filter.mpr ⟨hy,congrArg Prod.snd hh⟩⟩
    have h := card_le_card hs; rw [card_product] at h
    rw [sq]; convert! h.trans (Nat.mul_le_mul (hk e.1) (hk e.2)) using 1
    congr 1; ext z; simp only [mem_filter]

variable {U V : Type*} [Fintype U] [Fintype V]
variable (N : U→Finset V) (M : V→Finset U) (S : U→V→Finset (V×U))
variable (BU : Finset (U×U)) (BV : Finset (V×V))

/-- All path pairs and their two codegree upper bounds: convenient wrapper for a clipped
3-walk family obtained separately. -/
structure Valid (k d : ℕ) : Prop where
  dual : ∀ x a, a∈N x ↔ x∈M a
  nle : ∀ x, #(N x) ≤ d
  mle : ∀ a, #(M a) ≤ d
  steps : ∀ o c e, e∈S o c → e.1∈N o ∧ e.1∈N e.2 ∧ e.2∈M c
  small : ∀ o c e, e∈S o c → #(N o ∩ N e.2) ≤ k ∧ #(M e.1 ∩ M c) ≤ k

variable {N M S}
omit [Fintype U] [Fintype V] in
private lemma Valid.fst_fiber {k d} (h : Valid N M S k d) (o c a) :
    #((S o c).filter fun e ↦ e.1=a) ≤ k := by
  classical
  let t := (S o c).filter fun e ↦ e.1=a
  by_cases hn : t.Nonempty
  · obtain ⟨⟨b,x⟩,he⟩ := hn
    obtain ⟨hS,rfl⟩ := mem_filter.mp he
    refine le_trans ?_ (h.small o c _ hS).2
    apply card_le_card_of_injOn Prod.snd
    · intro e he'; obtain ⟨hs,ha⟩ := mem_filter.mp he'
      rcases h.steps _ _ _ hs with ⟨-,hw,hx⟩
      exact mem_inter.mpr ⟨ha ▸ (h.dual ..).1 hw,hx⟩
    · intro e he' f hf' hh; exact Prod.ext ((mem_filter.mp he').2.trans (mem_filter.mp hf').2.symm) hh
  · have := not_nonempty_iff_eq_empty.mp hn; change #t ≤ _; rw [this,card_empty]; exact Nat.zero_le _

omit [Fintype U] [Fintype V] in
private lemma Valid.snd_fiber {k d} (h : Valid N M S k d) (o c x) :
    #((S o c).filter fun e ↦ e.2=x) ≤ k := by
  classical
  let t := (S o c).filter fun e ↦ e.2=x
  by_cases hn : t.Nonempty
  · obtain ⟨⟨a,z⟩,he⟩ := hn
    obtain ⟨hs,rfl⟩ := mem_filter.mp he
    refine le_trans ?_ (h.small o c _ hs).1
    apply card_le_card_of_injOn Prod.fst
    · intro e he'; obtain ⟨hS,hx⟩ := mem_filter.mp he'
      rcases h.steps _ _ _ hS with ⟨hw,hy,-⟩
      exact mem_inter.mpr ⟨hw,hx ▸ hy⟩
    · intro e he' f hf' hh; exact Prod.ext hh ((mem_filter.mp he').2.trans (mem_filter.mp hf').2.symm)
  · have := not_nonempty_iff_eq_empty.mp hn; change #t ≤ _; rw [this,card_empty]; exact Nat.zero_le _

variable (S)
def Bad (e f : V×U) : Prop := (e.1,f.1)∈BV ∨ (e.2,f.2)∈BU

def rows (o : U) (a : Tri V) : Finset (V×Tri U) := univ.filter fun r ↦
  (((a.1,r.2.1),(a.2.1,r.2.2.1),(a.2.2,r.2.2.2)) : Tri (V×U)) ∈ goodCube (S o r.1) (Bad BU BV)

variable {S}
omit [Fintype U] [Fintype V] in
private lemma Valid.per_pencil {k d} (h : Valid N M S k d) (o c) :
    #(S o c)^3 ≤ #(goodCube (S o c) (Bad BU BV)) + 3*d*k^3*(#(localBad (N o) BV)+#(localBad (M c) BU)) := by
  classical
  let B := pairBad (S o c) (Bad BU BV)
  let A := pairBad (S o c) (fun x y ↦ (x.1,y.1)∈BV)
  let P := pairBad (S o c) (fun x y ↦ (x.2,y.2)∈BU)
  have hs : B ⊆ A∪P := by
    intro w hw; obtain ⟨hw,hb⟩ := mem_pairBad.mp hw
    rcases hb with hb|hb
    · exact mem_union_left _ (mem_pairBad.mpr ⟨hw,hb⟩)
    · exact mem_union_right _ (mem_pairBad.mpr ⟨hw,hb⟩)
  have ha : #A ≤ #(localBad (N o) BV)*k^2 := bad_lift _ _ _ _ (fun e he ↦ (h.steps _ _ e he).1) (h.fst_fiber o c)
  have hp : #P ≤ #(localBad (M c) BU)*k^2 := bad_lift _ _ _ _ (fun e he ↦ (h.steps _ _ e he).2.2) (h.snd_fiber o c)
  have hb : #B ≤ (#(localBad (N o) BV)+#(localBad (M c) BU))*k^2 := (card_le_card hs).trans <| (card_union_le ..).trans <| by
    rw [add_mul]; exact Nat.add_le_add ha hp
  have hc : #(S o c) ≤ d*k := (fiber_ub _ (N o) Prod.fst (fun e he ↦ (h.steps _ _ e he).1)
    (fun a _ ↦ h.fst_fiber o c a)).trans (Nat.mul_le_mul_right _ (h.nle o))
  apply (clip (S o c) (Bad BU BV)).trans
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc) hb).trans_eq (by ring)

lemma mem_rows {o : U} {a b l : V} {c : V} {x y z : U} :
    (c,x,y,z)∈rows S BU BV o (a,b,l) ↔
      ((a,x)∈S o c ∧ (b,y)∈S o c ∧ (l,z)∈S o c) ∧
      (¬Bad BU BV (a,x) (b,y) ∧ ¬Bad BU BV (a,x) (l,z) ∧ ¬Bad BU BV (b,y) (l,z)) := by
  simp only [rows,mem_filter,mem_univ,true_and,goodCube,mem_cube,tripleOK]

private lemma Valid.good_sum {k d : ℕ} (h : Valid N M S k d) (o : U) :
    ∑ c, #(goodCube (S o c) (Bad BU BV)) ≤ ∑ a ∈ cube (N o), #(rows S BU BV o a) := by
  classical
  let f (w : (_ : V) × Tri (V×U)) : (_ : Tri V) × (V×Tri U) :=
    ⟨(w.2.1.1,w.2.2.1.1,w.2.2.2.1),(w.1,w.2.1.2,w.2.2.1.2,w.2.2.2.2)⟩
  let g (w : (_ : Tri V) × (V×Tri U)) : (_ : V) × Tri (V×U) :=
    ⟨w.2.1,((w.1.1,w.2.2.1),(w.1.2.1,w.2.2.2.1),(w.1.2.2,w.2.2.2.2))⟩
  have hin : Injective f := LeftInverse.injective (g:=g) fun _ ↦ rfl
  let X := univ.sigma (fun c ↦ goodCube (S o c) (Bad BU BV))
  let Y := (cube (N o)).sigma (fun a ↦ rows S BU BV o a)
  have hm : Set.MapsTo f (↑X : Set _) (↑Y : Set _) := by
    rintro ⟨c,⟨a,x⟩,⟨b,y⟩,⟨l,z⟩⟩ he
    have ht := (mem_sigma.mp he).2
    obtain ⟨hu,hv,hw⟩ := mem_cube.mp (mem_filter.mp ht).1
    exact mem_sigma.mpr ⟨mem_cube.mpr ⟨(h.steps _ _ _ hu).1,(h.steps _ _ _ hv).1,(h.steps _ _ _ hw).1⟩,
      mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  simpa only [X,Y,Finset.card_sigma] using card_le_card_of_injOn _ hm hin.injOn

/-- Pigeonhole a single shared frame. `BU,BV` can for instance be the lists consisting of the
diagonal and the high-codegree pairs. No codegree bound for *every* pair is needed. -/
theorem exists_frame {k d K : ℕ} (h : Valid N M S k d)
    (ht : (Fintype.card U * Fintype.card V)^2 *
      (Fintype.card U * d^3 * K + 3*d*k^3*(Fintype.card U * mass BU N + Fintype.card V * mass BV M)) <
      (∑ o, ∑ c, #(S o c))^3) : ∃ (o : U) (a : Tri V), K < #(rows S BU BV o a) := by
  classical
  by_contra! hr
  have hj := pow_sum_le_card_mul_sum_pow (s:=univ) (f:=fun w : U×V ↦ #(S w.1 w.2)) (fun _ _ ↦ Nat.zero_le _) 2
  simp only [card_univ,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_id] at hj
  have hsum (o : U) : ∑ c, #(goodCube (S o c) (Bad BU BV)) ≤ d^3*K := by
    refine (h.good_sum BU BV o).trans ?_
    have hb := sum_le_sum (s:=cube (N o)) (fun a _ ↦ hr o a)
    simp only [sum_const,nsmul_eq_mul,card_cube,Nat.cast_id] at hb
    exact hb.trans <| Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h.nle o) _)
  have hP := sum_le_sum (s:=univ) (fun o _ ↦ sum_le_sum (s:=univ) (fun c _ ↦ h.per_pencil BU BV o c))
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at hP
  have hX := localBad_sum BU N M h.dual
  have hA := localBad_sum BV M N (fun a x ↦ (h.dual x a).symm)
  have hg := sum_le_sum (s:=univ) (fun o _ ↦ hsum o)
  simp only [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at hg
  have hh : (∑ o, ∑ c, #(S o c)^3) ≤ Fintype.card U * d^3*K +
      3*d*k^3*(Fintype.card U*mass BU N + Fintype.card V*mass BV M) := by
    rw [hX,hA] at hP
    linarith only [hP,hg]
  exact ht.not_ge <| hj.trans (Nat.mul_le_mul_left _ hh)

end Erdos713.RoughCube
