import Submission.E101.Additive.SamplerCount
import Submission.E101.Additive.TerminalCorners

/-! # A triangle-removal step on translated scalar slices

Sample the plane `s + x • u + y • v` using two *scalar* parameters. Sum over
all offsets, then charge a given start/step word at most `|B|²` times. This
avoids slicing by a completed field basis (it even tolerates degeneracy).
-/
noncomputable section
open Finset SimpleGraph
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

private def planeWords (B : Finset ℝ) (F : Finset (ℝ × ℝ)) :=
  (B ×ˢ B ×ˢ (B-B)).filter fun p => (p.1,p.2.1) ∈ F ∧ (p.1+p.2.2,p.2.1) ∈ F ∧ (p.1,p.2.1+p.2.2) ∈ F

private theorem plane_mass (C K : ℕ) (hK : 0 < K) : ∃ Q : ℕ, 0 < Q ∧ ∀ (B : Finset ℝ) (F : Finset (ℝ × ℝ)),
    (B+B).card ≤ C*B.card → F ⊆ B ×ˢ B → B.card^2 ≤ K*F.card → B.card^3 ≤ Q*(planeWords B F).card := by
  let e : ℝ := ((K : ℝ)*(2+C)^2)⁻¹
  have ep : 0 < e := by dsimp [e]; positivity
  have bp := triangleRemovalBound_pos ep
  obtain ⟨Q,hQ⟩ := exists_nat_gt (triangleRemovalBound e)⁻¹
  have q0 : 0 < Q := Nat.cast_pos.mp ((inv_pos.mpr bp).trans hQ)
  refine ⟨Q,q0,?_⟩
  intro B F cost sub mass
  let Z := B+B
  let T : Finset (B × B × Z) := univ.filter fun p => (p.1.val,p.2.1.val) ∈ F ∧ p.2.2.val=p.1.val+p.2.1.val
  have into : F ⊆ T.image (fun w => (w.1.val,w.2.1.val)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp (sub h)
    exact mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨a+b,add_mem_add ha hb⟩),mem_filter.mpr ⟨mem_univ _,h,rfl⟩,rfl⟩
  have total : B.card+B.card+Z.card ≤ (2+C)*B.card := by dsimp [Z]; rw [add_mul]; omega
  have m : e * (((Fintype.card B + Fintype.card B + Fintype.card Z)^2 : ℕ) : ℝ) ≤ T.card := by
    simp only [Fintype.card_coe,Nat.cast_pow]; rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (K:ℝ)*(2+C)^2)]
    have h : (B.card+B.card+Z.card)^2 ≤ T.card*(K*(2+C)^2) := calc
      _ ≤ ((2+C)*B.card)^2 := Nat.pow_le_pow_left total 2
      _ = (2+C)^2*B.card^2 := mul_pow ..
      _ ≤ (2+C)^2*(K*T.card) := Nat.mul_le_mul_left _ (mass.trans
        (Nat.mul_le_mul_left _ ((card_le_card into).trans card_image_le)))
      _ = _ := by ring
    exact_mod_cast h
  obtain ⟨W,lower,pass⟩ := corner_words (fun x : B => x.val) (fun y : B => y.val) (fun z : Z => z.val)
    Subtype.coe_injective Subtype.coe_injective Subtype.coe_injective T (fun _ _ _ h => (mem_filter.mp h).2.2) e m
  have valid : ∀ p ∈ T.image (fun w => (w.1.val,w.2.1.val)), p ∈ F := by
    intro p hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp; exact (mem_filter.mp hw).2.1
  have incl : W ⊆ planeWords B F := by
    rintro ⟨x,y,h⟩ hw
    obtain ⟨a,b,c⟩ := pass x y h hw
    have xy := mem_product.mp (sub (valid _ a))
    have hh : h ∈ B-B := by simpa using sub_mem_sub (mem_product.mp (sub (valid _ b))).1 xy.1
    exact mem_filter.mpr ⟨mk_mem_product xy.1 (mk_mem_product xy.2 hh),valid _ a,valid _ b,valid _ c⟩
  have e1 : triangleRemovalBound e * (B.card : ℝ)^3 ≤ (planeWords B F).card := by
    refine le_trans ?_ (lower.trans (by exact_mod_cast card_le_card incl)); simp only [Fintype.card_coe,Nat.cast_add]; gcongr; linarith
  have q : (1 : ℝ) ≤ Q * triangleRemovalBound e := (div_le_iff₀ bp).mp (by simpa using hQ.le)
  exact_mod_cast (calc (B.card : ℝ)^3 = 1*B.card^3 := by ring
                       _ ≤ ((Q : ℝ)*triangleRemovalBound e)*B.card^3 := by gcongr
                       _ ≤ Q*(planeWords B F).card := by rw [mul_assoc]; gcongr)

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The actual words for an arbitrary prescribed pair of displacement vectors. -/
def triWords (X : Finset G) (H : Finset ℝ) (u v : G) := (X ×ˢ H).filter fun w =>
  w.1+w.2 • u ∈ X ∧ w.1+w.2 • v ∈ X

theorem mem_triWords {X : Finset G} {H : Finset ℝ} {u v : G} {w : G × ℝ} : w ∈ triWords X H u v ↔
    w ∈ X ×ˢ H ∧ w.1+w.2 • u ∈ X ∧ w.1+w.2 • v ∈ X := mem_filter

/-- Every retained dense set works, with the same constant. The offset list
is a *geometric* upper bound for translating slices, not a growth hypothesis
on the original labels. -/
theorem triangle_mass (C K : ℕ) (hC : 0 < C) (hK : 0 < K) : ∃ Q : ℕ, 0 < Q ∧
    ∀ (D : ℕ) (X S : Finset G) (B : Finset ℝ) (u v : G),
    0 < B.card → D ≤ K*X.card → S.card ≤ C*D → (B+B).card ≤ C*B.card →
    (∀ a ∈ X, ∀ x ∈ B, ∀ y ∈ B, a-x • u-y • v ∈ S) → D*B.card ≤ Q*(triWords X (B-B) u v).card := by
  obtain ⟨q,q0,localBound⟩ := plane_mass C (2*K*C) (by positivity)
  refine ⟨2*K*q,by positivity,?_⟩
  intro D X S B u v bpos xd sc bc offsets
  let sl (s : G) := (B ×ˢ B).filter fun w => s+w.1 • u+w.2 • v ∈ X
  have count : X.card*B.card^2 ≤ ∑ s ∈ S, (sl s).card := by
    rw [←card_sigma, pow_two,←card_product B B,←card_product]
    apply card_le_card_of_injOn (fun p : G × ℝ × ℝ => Sigma.mk (p.1-p.2.1 • u-p.2.2 • v) (p.2) : _ → Σ _ : G, ℝ × ℝ)
    · rintro ⟨a,x,y⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h; obtain ⟨hx,hy⟩ := mem_product.mp hb
      exact mem_sigma.mpr ⟨offsets a ha x hx y hy,mem_filter.mpr ⟨hb,by dsimp; convert ha using 1; abel⟩⟩
    · rintro ⟨a,x,y⟩ _ ⟨a',x',y'⟩ _ eqn
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (congrArg (fun p : Σ _ : G, ℝ × ℝ => p.2) eqn)
      exact Prod.ext (sub_left_inj.mp (sub_left_inj.mp (congrArg Sigma.fst eqn))) rfl
  have mass : D*B.card^2 ≤ K*∑ s ∈ S, (sl s).card := calc
    _ ≤ (K*X.card)*B.card^2 := Nat.mul_le_mul_right _ xd
    _ = K*(X.card*B.card^2) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left K count
  obtain ⟨H,_,hs,rich⟩ := popular S (fun s => (sl s).card) (Nat.pow_pos bpos) hC sc
    (fun _ _ => (card_filter_le ..).trans_eq (by rw [card_product,pow_two])) mass
  let W := triWords X (B-B) u v
  let Y := H.sigma fun s => planeWords B (sl s)
  have upper : Y.card ≤ W.card*B.card^2 := by
    rw [pow_two,←card_product B B,←card_product]
    apply card_le_card_of_injOn (fun p : Σ _ : G, ℝ × ℝ × ℝ =>
      ((p.1+p.2.1 • u+p.2.2.1 • v,p.2.2.2),(p.2.1,p.2.2.1)))
    · rintro ⟨s,x,y,h⟩ hp
      obtain ⟨inside,base,hx,hy⟩ := mem_filter.mp (mem_sigma.mp hp).2
      obtain ⟨xb,yb,hb⟩ := (mem_product.mp inside).imp_right mem_product.mp
      apply mk_mem_product _ (mk_mem_product xb yb)
      refine mem_triWords.mpr ⟨mk_mem_product (mem_filter.mp base).2 hb,?_,?_⟩
      · convert (mem_filter.mp hx).2 using 1; dsimp; rw [add_smul]; abel
      · convert (mem_filter.mp hy).2 using 1; dsimp; rw [add_smul]; abel
    · rintro ⟨s,x,y,h⟩ _ ⟨s',x',y',h'⟩ _ eqn
      obtain ⟨ea,exy⟩ := Prod.mk.inj eqn; obtain ⟨rfl,rfl⟩ := Prod.mk.inj exy
      obtain ⟨es,rfl⟩ := Prod.mk.inj ea
      obtain rfl := add_right_cancel (add_right_cancel es); rfl
  have e : H.card*B.card^3 ≤ q*Y.card := by
    rw [card_sigma,mul_sum,←sum_const_nat (f := fun _ : G => B.card^3) (s := H) (by simp)]
    exact sum_le_sum fun s h => localBound B (sl s) bc (filter_subset ..) (rich s h)
  apply Nat.le_of_mul_le_mul_right (c := B.card^2) _ (Nat.pow_pos bpos)
  calc _ = D*B.card^3 := by ring
       _ ≤ (2*K*H.card)*B.card^3 := Nat.mul_le_mul_right _ hs
       _ = (2*K)*(H.card*B.card^3) := by ring
       _ ≤ (2*K)*(q*(W.card*B.card^2)) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ upper))
       _ = _ := by ring

end E101.Terminal.Sampler
