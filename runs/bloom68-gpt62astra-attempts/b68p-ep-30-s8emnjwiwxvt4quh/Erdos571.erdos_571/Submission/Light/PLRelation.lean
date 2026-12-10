import Submission.Light.PLPortLaw

/-! # Fixed powers and fractions for the two actual port lists -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance relationFinsetDecEq {ι : Type} : DecidableEq (Finset ι) := fun _ _ => propDecidable _
variable {V : Type}

/-- Split a degree sum at a rational threshold without rounding. -/
private theorem split_sum {α : Type} (X : Finset α) (m : α→ℕ) (B d D : ℕ) (hD : ∀ x∈X, m x≤D) :
    B*(∑ x∈X, m x) ≤ X.card*d + B*(X.filter (fun x => d≤B*m x)).card*D := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have h₁ := ih (fun y hy => hD y (mem_insert_of_mem hy)); have h₂ := Nat.mul_le_mul_left B (hD x (mem_insert_self ..))
    have hn : x∉S.filter (fun x => d≤B*m x) := fun h => hx (mem_filter.mp h).1
    by_cases h : d≤B*m x <;> simp only [sum_insert hx,card_insert_of_notMem hx,filter_insert,h,if_true,if_false,card_insert_of_notMem hn]
    · nlinarith only [h₁,h₂]
    · nlinarith only [h₁,lt_of_not_ge h]

/-- Only a constant list of actual left cuts is ever binned. Select a whole
right class having the same incidence pattern; there are at most 2^s such
classes regardless of n and B. -/
private theorem select_lists (X Y : Finset V) (E : Finset (V×V)) {K d A t : ℕ} (hd : 0<d) (hs : E⊆X×ˢY)
    (smallX : X.card≤K*d) (smallY : Y.card≤K*d) (mass : d^2≤A*E.card) :
    let B := 2*(A+1)*(K+1)
    let s := 2*B*(t*K+1)
    ∃ L⊆X, d≤B*L.card ∧ ∀ l : Fin s ↪ V, (∀ i, l i∈L) → ∃ u : Fin t ↪ Fin s, ∃ R⊆Y,
      d≤(2*B*2^s)*R.card ∧ ∀ i, ∀ v∈R, (l (u i),v)∈E := by
  let B := 2*(A+1)*(K+1)
  let s := 2*B*(t*K+1)
  let N (x : V) := Y.filter (fun v => (x,v)∈E)
  have card : E.card = ∑ x∈X, (N x).card := by
    rw [card_eq_sum_card_fiberwise (show (↑E:Set (V×V)).MapsTo Prod.fst X from fun e he => (mem_product.mp (hs he)).1)]
    apply sum_congr rfl; intro x hx
    have eq : E.filter (fun p => p.1=x)={x}×ˢ(N x) := by
      ext ⟨u,v⟩; simp only [mem_filter,mem_product,mem_singleton,N]; constructor
      · rintro ⟨h,rfl⟩; exact ⟨rfl,(mem_product.mp (hs h)).2,h⟩
      · rintro ⟨rfl,_,h⟩; exact ⟨h,rfl⟩
    rw [eq,card_product,card_singleton,one_mul]
  let L := X.filter (fun x => d≤B*(N x).card)
  have hsum := split_sum X (fun x => (N x).card) B d (K*d) (fun x _ => (card_filter_le ..).trans smallY)
  rw [← card] at hsum
  have hm : d≤B*L.card := by
    have h₁ := (Nat.mul_le_mul_left A hsum); have h₂ := Nat.mul_le_mul_left B mass
    have h₃ := Nat.mul_le_mul_left A (Nat.mul_le_mul_right d smallX)
    have h₄ : 2*(A*K)+1≤B := by dsimp [B]; nlinarith
    have h₅ := Nat.mul_le_mul_right (d^2) h₄
    have half : A*K*d^2+A*K*d^2 ≤ B*d^2 := by nlinarith only [h₅]
    have h₆ : (B*d)*d ≤ (B*d)*(B*L.card) := by
      have h₇ := Nat.mul_le_mul_right (B*L.card*d) (show 2*(A*K)≤B by omega)
      change _ ≤ A*(X.card*d+B*L.card*(K*d)) at h₁
      nlinarith only [h₁,h₂,h₃,half,h₇]
    exact Nat.le_of_mul_le_mul_left h₆ (Nat.mul_pos (by dsimp [B]; positivity) hd)
  refine ⟨L,filter_subset _ _,hm,?_⟩
  intro l hl
  let pattern (v : V) := univ.filter fun i : Fin s => (l i,v)∈E
  let rich := Y.filter (fun v => t≤(pattern v).card)
  have cross : (∑ i : Fin s, (N (l i)).card) = ∑ v∈Y,(pattern v).card := by simp_rw [N,pattern,card_filter]; rw [sum_comm]
  have many : s*d ≤ B*(∑ v∈Y,(pattern v).card) := by
    have H := sum_le_sum (s := (univ : Finset (Fin s))) (fun i _ => (mem_filter.mp (hl i)).2)
    simpa [← mul_sum,cross,nsmul_eq_mul] using H
  have hsum := split_sum Y (fun v => (pattern v).card) 1 t s (fun v _ => by simpa using (pattern v).card_le_univ)
  simp only [one_mul] at hsum
  have h₁ := many.trans (Nat.mul_le_mul_left _ hsum)
  have h₂ := Nat.mul_le_mul_left (B*t) smallY
  have hden : d ≤ 2*B*rich.card := by
    have hsmall : 2*(B*t*K) ≤ s := by dsimp [s]; nlinarith only []
    have h₃ := Nat.mul_le_mul_right d hsmall
    change s*d ≤ B*(Y.card*t+rich.card*s) at h₁
    exact Nat.le_of_mul_le_mul_left (c := s) (by nlinarith only [h₁,h₂,h₃]) (by dsimp [s,B]; positivity)
  have hrich : rich.Nonempty := by by_contra! hh; rw [hh,card_empty,mul_zero] at hden; omega
  obtain ⟨P,hP,hmax⟩ := exists_max_image (rich.image pattern) (fun p => (slice rich pattern p).card) (hrich.image pattern)
  have hcard := card_le_fibres rich pattern hmax
  have htype : (rich.image pattern).card≤2^s := by simpa using (rich.image pattern).card_le_univ
  obtain ⟨v,hv,hvP⟩ := mem_image.mp hP
  have htP : t≤P.card := hvP ▸ (mem_filter.mp hv).2
  let f : Fin t ↪ P := (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using htP)).some
  refine ⟨f.trans (Function.Embedding.subtype _),slice rich pattern P,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · exact hden.trans ((Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul_right _ htype))).trans_eq (by ring))
  · intro i w hw; have e := (mem_slice.mp hw).2
    have hi : (f i).val∈pattern w := by rw [e]; exact (f i).prop
    exact (mem_filter.mp hi).2

/-- Verified PG relation input for all hosts, at fixed initial demand A,t. -/
theorem relation_law (K : ℕ) : RelationLaw K := by
  intro A t; let B := 2*(A+1)*(K+1); let s := 2*B*(t*K+1)
  refine ⟨s,by dsimp [s,B]; positivity,B,2*B*2^s,?_⟩
  intro w hd z y E sub hm
  exact select_lists (w.G.neighborFinset z) (w.G.neighborFinset y) E hd sub (by simpa using w.deg z) (by simpa using w.deg y) hm

end
end PP.PL
