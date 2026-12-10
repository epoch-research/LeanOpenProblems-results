import FormalConjecturesUtil

/-! # A common alternative from seven prescribed unit-circle witnesses

No ordering or reality assumption is needed. We work over a field in split
coordinates, in which incidence is `(x-a)*(y-b)=1`. If one site is required
to belong to seven *distinct* circles, with the circle at each slot already
constrained to pass through a fixed pair of distinct sites, then there are
at most two possible sites. -/

namespace Erdos104.SevenFiber

open Finset

/-- A predicate satisfied by at most two distinct values. -/
def AtMostTwo {α : Type*} (P : α → Prop) : Prop :=
  ∀ ⦃x y z⦄, P x → P y → P z → x = y ∨ x = z ∨ y = z

/-- Abstract proper-candidate relation for a matching list of witnesses. -/
def Candidate {ι α β : Type*} (R : ι → β → Prop) (G : α → β → Prop) (p : α) : Prop :=
  ∃ f : ι ↪ β, ∀ i, R i (f i) ∧ G p (f i)

private theorem agree_le {ι α β : Type*} [Fintype ι] [DecidableEq β]
    {G : α → β → Prop} {p q : α} (h : AtMostTwo (fun b => G p b ∧ G q b))
    (f g : ι ↪ β) (hf : ∀ i, G p (f i)) (hg : ∀ i, G q (g i)) :
    (univ.filter (fun i => f i = g i)).card ≤ 2 := by
  by_contra! hc
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp hc
  have hit x (h' : f x = g x) : G p (f x) ∧ G q (f x) := ⟨hf _,h' ▸ hg _⟩
  rcases h (hit _ (mem_filter.mp hi).2) (hit _ (mem_filter.mp hj).2)
             (hit _ (mem_filter.mp hk).2) with e|e|e
  · exact ij (f.injective e)
  · exact ik (f.injective e)
  · exact jk (f.injective e)

/-- Three proper assignments would need to agree in one pair at every slot,
    but each of the three pairs can agree at only two slots. -/
theorem candidate_seven {ι α β : Type*} [Fintype ι]
    {R : ι → β → Prop} {G : α → β → Prop}
    (rows : ∀ i, AtMostTwo (R i)) (pair : ∀ ⦃p q⦄, p ≠ q → AtMostTwo (fun b => G p b ∧ G q b))
    (hcard : 7 ≤ Fintype.card ι) : AtMostTwo (Candidate R G) := by
  classical
  intro p q r hp hq hr
  by_contra! hne
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  obtain ⟨j,hj⟩ := hr
  let A := univ.filter (fun i => f i = g i)
  let B := univ.filter (fun i => f i = j i)
  let C := univ.filter (fun i => g i = j i)
  have a : A.card ≤ 2 := agree_le (pair hne.1) f g (fun i => (hf i).2) (fun i => (hg i).2)
  have b : B.card ≤ 2 := agree_le (pair hne.2.1) f j (fun i => (hf i).2) (fun i => (hj i).2)
  have c : C.card ≤ 2 := agree_le (pair hne.2.2) g j (fun i => (hg i).2) (fun i => (hj i).2)
  have hu : univ ⊆ A ∪ B ∪ C := by
    intro i _
    simpa [A,B,C,or_assoc] using rows i (hf i).1 (hg i).1 (hj i).1
  have h := card_le_card hu
  simp only [card_univ] at h
  have h' := card_union_le (A∪B) C
  have h'' := card_union_le A B
  omega

variable {K : Type*} [Field K]

/-- Unit-circle incidence after splitting the Euclidean norm form. -/
def Circle (p b : K × K) : Prop := (b.1-p.1)*(b.2-p.2) = 1

private lemma fiber_poly {p r b : K × K} (h : Circle p b ∧ Circle r b) :
    (r.2-p.2)*(b.1-p.1)*(b.1-r.1)=p.1-r.1 := by
  obtain ⟨hp,hr⟩ := h
  dsimp [Circle] at hp hr
  linear_combination (b.1-r.1)*hp-(b.1-p.1)*hr

private lemma eq_of_same_x {p b b' : K × K} (h : Circle p b) (h' : Circle p b') (he : b.1=b'.1) : b=b' := by
  dsimp [Circle] at h h'
  have hn : b'.1-p.1 ≠ 0 := fun e => by rw [e, zero_mul] at h'; exact zero_ne_one h'
  apply Prod.ext he
  rw [he] at h
  exact sub_left_injective <| mul_left_cancel₀ hn (h.trans h'.symm)

/-- Two different split unit circles have at most two common points (including
    when the characteristic is 2 or the centers differ by an isotropic vector). -/
theorem circle_pair ⦃p r : K × K⦄ (hpr : p ≠ r) : AtMostTwo (fun b => Circle p b ∧ Circle r b) := by
  intro b c d hb hc hd
  have pb := fiber_poly hb
  have nr : r.2-p.2 ≠ 0 := by
    intro he; rw [he,zero_mul,zero_mul] at pb
    exact hpr (Prod.ext (sub_eq_zero.mp pb.symm) (sub_eq_zero.mp he).symm)
  have hder (v : K × K) (hv : Circle p v ∧ Circle r v) :
      v.1=b.1 ∨ v.1+b.1=p.1+r.1 := by
    have hv' := fiber_poly hv
    have hh : (r.2-p.2)*(v.1-b.1)*(v.1+b.1-(p.1+r.1))=0 := by linear_combination hv'-pb
    rcases mul_eq_zero.mp hh with e|e
    · exact Or.inl <| sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nr)
    · exact Or.inr <| sub_eq_zero.mp e
  rcases hder c hc with e|e
  · exact Or.inl (eq_of_same_x hb.1 hc.1 e.symm)
  rcases hder d hd with h|h
  · exact Or.inr <| Or.inl (eq_of_same_x hb.1 hd.1 h.symm)
  · exact Or.inr <| Or.inr (eq_of_same_x hc.1 hd.1 (add_right_cancel (e.trans h.symm)))

/-- Seven ordered pairs determine at most two candidate sites. -/
theorem circle_candidates {ι : Type*} [Fintype ι] (a b : ι → K × K)
    (hab : ∀ i, a i ≠ b i) (hI : 7 ≤ Fintype.card ι) :
    AtMostTwo (Candidate (fun i c => Circle (a i) c ∧ Circle (b i) c) Circle) :=
  candidate_seven (fun i => circle_pair <| hab i) (fun {_ _} h => circle_pair h) hI

/-- Coordinatewise field equivalence. -/
def move (σ : K ≃+* K) (p : K × K) : K × K := (σ p.1,σ p.2)

private lemma move_inj (σ : K ≃+* K) : Function.Injective (move σ) := by
  intro p q h
  exact Prod.ext (σ.injective <| congrArg Prod.fst h) (σ.injective <| congrArg Prod.snd h)

private lemma moved_circle (σ : K ≃+* K) {p c : K × K} (h : Circle p c) :
    Circle (move σ p) (move σ c) := by
  simpa only [Circle,move,map_sub,map_mul,map_one] using congrArg σ h

private lemma moved_candidate {ι : Type*} {a b : ι → K × K} {p : K × K} (σ : K ≃+* K)
    (ha : ∀ i, move σ (a i)=a i) (hb : ∀ i, move σ (b i)=b i)
    (hp : Candidate (fun i c => Circle (a i) c ∧ Circle (b i) c) Circle p) :
    Candidate (fun i c => Circle (a i) c ∧ Circle (b i) c) Circle (move σ p) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f.trans ⟨_,move_inj σ⟩,?_⟩
  intro i
  obtain ⟨⟨hx,hy⟩,hz⟩ := hf i
  change (Circle (a i) (move σ (f i)) ∧ Circle (b i) (move σ (f i))) ∧ _
  exact ⟨⟨ha i ▸ moved_circle σ hx, hb i ▸ moved_circle σ hy⟩,moved_circle σ hz⟩

/-- If either of two field automorphisms fixing all witness pairs moves a
site, the moved site has only one possible value, irrespective of which
stabilizers elsewhere in the incidence graph were used. -/
theorem unique_alternative {ι : Type*} [Fintype ι] {a b : ι → K × K} {p : K × K}
    (hab : ∀ i, a i ≠ b i) (hI : 7 ≤ Fintype.card ι)
    (hp : Candidate (fun i c => Circle (a i) c ∧ Circle (b i) c) Circle p)
    (σ τ : K ≃+* K) (ha : ∀ i, move σ (a i)=a i) (hb : ∀ i, move σ (b i)=b i)
    (ha' : ∀ i, move τ (a i)=a i) (hb' : ∀ i, move τ (b i)=b i)
    (hσ : move σ p ≠ p) (hτ : move τ p ≠ p) : move σ p = move τ p := by
  have ht := circle_candidates a b hab hI hp (moved_candidate σ ha hb hp) (moved_candidate τ ha' hb' hp)
  exact (ht.resolve_left hσ.symm).resolve_left hτ.symm

end Erdos104.SevenFiber
