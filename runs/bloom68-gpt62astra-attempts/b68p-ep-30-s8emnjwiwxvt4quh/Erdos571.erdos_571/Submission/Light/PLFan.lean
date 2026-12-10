import Submission.Light.PLStems

/-! # Simultaneously fixing all terminal roots of a two-edge fan -/
namespace PP.PL
open Finset SimpleGraph Filter
noncomputable section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : ℕ} {z : V}

structure Bouquet (G : SimpleGraph V) (B : ℕ) (z : V) (m : ℕ) where
  X : Finset V
  live : X.Nonempty
  tips : Fin m ↪ V
  mids : V → Fin m → V
  inj : ∀ x∈X, Function.Injective (mids x)
  mem : ∀ x∈X, ∀ i, (mids x i,tips i)∈rays G B z x

private theorem restrict_ray (G : SimpleGraph V) (B : ℕ) (z x : V) (P Q : Finset V) {D : ℕ}
    (hd : ∀ v, G.degree v ≤ D) :
    (rays G B z x).card ≤ ((rays G B z x).filter fun p => p.1∉P ∧ p.2∉Q).card + (P.card+Q.card)*D := by
  let S := rays G B z x
  let A := S.filter fun p => p.1∉P ∧ p.2∉Q
  let L := S.filter fun p => p.1∈P
  let R := S.filter fun p => p.2∈Q
  have h : S ⊆ A∪(L∪R) := by intro v hv; simp [A,L,R,hv]; tauto
  have hl := card_le_preimages S P Prod.fst (fun i _ => (ray_left i).trans (hd i))
  have hr := card_le_preimages S Q Prod.snd (fun i _ => (ray_right i).trans (hd i))
  have := (card_le_card h).trans (card_union_le ..); have := card_union_le L R
  change L.card ≤ _ at hl; change R.card ≤ _ at hr; change S.card ≤ A.card+_
  rw [add_mul]; omega

/-- At a fixed stem choose a common next tip while forbidding all earlier
mids and tips within that lane. The loss per step involves B, but only in the
coefficient needed *after* the exception allowance has been chosen. -/
private theorem more {m H K d : ℕ} (P : Bouquet G B z m)
    (hd : 0<d) (deg : ∀ v, G.degree v≤K*d) (rich : ∀ x∈P.X, d^2 ≤ H*(rays G B z x).card)
    (big : 4*H*m*K ≤ d) : ∃ P' : Bouquet G B z (m+1), P'.X ⊆ P.X ∧
      P.X.card*d^2 ≤ (2*H*(B+1)*Fintype.card V)*P'.X.card := by
  let M x := univ.image (P.mids x)
  let T := univ.image P.tips
  let free x := (rays G B z x).filter (fun p => p.1∉M x ∧ p.2∉T)
  let S x := (free x).image Prod.snd
  have hT : T.card ≤ m := by simpa [T] using (card_image_le (f := P.tips) (s := univ))
  have hM (x) : (M x).card ≤ m := by simpa [M] using (card_image_le (f := P.mids x) (s := univ))
  have hf (x) (hx : x∈P.X) : d^2 ≤ 2*H*(free x).card := by
    have h := restrict_ray G B z x (M x) T deg
    change (rays G B z x).card ≤ (free x).card + _ at h
    have h₁ := Nat.mul_le_mul_right (K*d) (Nat.add_le_add (hM x) hT)
    have h₂ := Nat.mul_le_mul_right d big
    nlinarith only [rich x hx,Nat.mul_le_mul_left (2*H) h,Nat.mul_le_mul_left (2*H) h₁,h₂]
  have hs (x) (hx : x∈P.X) : d^2 ≤ (2*H*(B+1))*(S x).card := by
    have h := card_le_fibres (free x) Prod.snd (m := B+1) (fun v _ =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ((ray_mult v).trans (Nat.le_succ _)))
    simpa [S,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using (hf x hx).trans (Nat.mul_le_mul_left (2*H) h)
  let X v := P.X.filter fun x => v∈S x
  have hV : Nonempty V := ⟨z⟩
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun i => (X i).card) univ_nonempty
  have hc : ∑ x ∈ P.X, (S x).card = ∑ i, (X i).card := by
    simp_rw [X,card_filter,sum_comm (s := univ) (t := P.X)]
    apply sum_congr rfl; intro x hx; simp
  have hm : P.X.card*d^2 ≤ (2*H*(B+1)*Fintype.card V)*(X v).card := calc
    _ ≤ ∑ x ∈ P.X, (2*H*(B+1))*(S x).card := by simpa using sum_le_sum (s := P.X) (fun x hx => hs x hx)
    _ = (2*H*(B+1))*(∑ i, (X i).card) := by rw [← mul_sum,hc]
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*H*(B+1)) (sum_le_card_nsmul univ (fun i => (X i).card) (X v).card hv)
  have halive : (X v).Nonempty := card_pos.mp (by by_contra! h; have hp := Nat.mul_pos (card_pos.mpr P.live) (show 0<d^2 from Nat.pow_pos hd); simp only [show (X v).card=0 by omega,mul_zero] at hm; omega)
  have hex (x) (hx : x∈X v) : ∃ w, (w,v)∈free x := by
    obtain ⟨⟨w,y⟩,hh,rfl⟩ := mem_image.mp (mem_filter.mp hx).2
    exact ⟨w,hh⟩
  let w x := if hx : x∈X v then (hex x hx).choose else z
  have hw x (hx : x∈X v) : (w x,v)∈free x := by simpa [w,hx] using (hex x hx).choose_spec
  have hvT : v∉T := by obtain ⟨x,hx⟩ := halive; exact (mem_filter.mp (hw x hx)).2.2
  let tips : Fin (m+1) ↪ V := ⟨Fin.cons v P.tips,Fin.cons_injective_iff.mpr ⟨by simpa [T] using hvT,P.tips.injective⟩⟩
  refine ⟨⟨X v,halive,tips,(fun x => Fin.cons (w x) (P.mids x)),?_,?_⟩,filter_subset ..,hm⟩
  · intro x hx
    apply Fin.cons_injective_iff.mpr
    exact ⟨by simpa [M] using (mem_filter.mp (hw x hx)).2.1,P.inj x (mem_filter.mp hx).1⟩
  · intro x hx i; cases i using Fin.cases with
    | zero => exact (mem_filter.mp (hw x hx)).1
    | succ j => exact P.mem x (mem_filter.mp hx).1 j

/-- Quantitative output before the final big-coefficient comparison. -/
theorem bouquet_many (G : SimpleGraph V) {B d H K m : ℕ} (z : V) (X : Finset V)
    (hd : 0<d) (de : ∀ v, G.degree v ≤ K*d) (hs : d≤H*X.card)
    (rich : ∀ x∈X, d^2≤H*(rays G B z x).card) (big : 4*H*m*K≤d) :
    ∃ P : Bouquet G B z m, P.X⊆X ∧ d^(2*m+1) ≤ H*(2*H*(B+1)*Fintype.card V)^m*P.X.card := by
  induction m with
  | zero =>
    have hX : X.Nonempty := card_pos.mp (by by_contra! h; simp [show X.card=0 by omega] at hs; omega)
    let P : Bouquet G B z 0 := ⟨X,hX,⟨Fin.elim0,fun x => x.elim0⟩,(fun _ => Fin.elim0),fun _ _ x => x.elim0,fun _ _ x => x.elim0⟩
    exact ⟨P,Subset.rfl,by simpa [P] using hs⟩
  | succ j ih =>
    obtain ⟨P,hP,hq⟩ := ih (by nlinarith only [big,Nat.mul_le_mul_right K (Nat.mul_le_mul_left (4*H) (Nat.le_succ j))])
    obtain ⟨P',hh,hq'⟩ := more P hd de (fun x hx => rich x (hP hx)) (by nlinarith only [big,Nat.mul_le_mul_right K (Nat.mul_le_mul_left (4*H) (Nat.le_succ j))])
    refine ⟨P',hh.trans hP,?_⟩
    let L := 2*H*(B+1)*Fintype.card V
    change d^(2*j+1) ≤ H*L^j*P.X.card at hq
    change P.X.card*d^2 ≤ L*P'.X.card at hq'
    change _ ≤ H*L^(j+1)*P'.X.card
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,pow_succ L]
    nlinarith only [Nat.mul_le_mul_right (d^2) hq,Nat.mul_le_mul_left (H*L^j) hq']

end
end PP.PL
