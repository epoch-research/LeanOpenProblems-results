import Submission.QuadraticCompletion
import Submission.GapTriples
/-! # Integer cropping of a cyclic three-sum set by its largest ordered gap -/
open Finset
namespace Erdos241.SingerGap
open QuadraticCompletion

def Strong {m : ℕ} (B : Finset (ZMod m)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
    x+y+z=u+v+w → ({x,y,z}:Multiset _)={u,v,w}

private theorem projective_set (p : ℕ) [Fact p.Prime] :
    ∃ B : Finset (ZMod (p^3+p^2+p+1)), B.card=p+1 ∧ Strong B := by
  classical
  let t := primeQuartic p
  let E := Group (ZMod p) (GaloisField p 4)
  let m := Nat.card (ZMod p)^3 + Nat.card (ZMod p)^2 + Nat.card (ZMod p) + 1
  let e : E ≃* Multiplicative (ZMod m) := t.exponentEquiv
  let l := e.toEquiv.trans Multiplicative.toAdd
  let B := l '' t.line
  have h₁ : B.ncard=Nat.card (ZMod p)+1 := (Set.ncard_image_of_injective _ l.injective).trans t.line_ncard
  have hs : Strong B.toFinset := by
    intro x hx y hy z hz u hu v hv w hw he
    simp only [Set.mem_toFinset] at hx hy hz hu hv hw
    obtain ⟨x,hx,rfl⟩ := hx; obtain ⟨y,hy,rfl⟩ := hy; obtain ⟨z,hz,rfl⟩ := hz
    obtain ⟨u,hu,rfl⟩ := hu; obtain ⟨v,hv,rfl⟩ := hv; obtain ⟨w,hw,rfl⟩ := hw
    have he' : x*y*z=u*v*w := by
      apply e.injective
      change e x * e y * e z = e u * e v * e w at he
      rwa [map_mul,map_mul,map_mul,map_mul]
    have eq := t.line_B3 ({x,y,z}) ({u,v,w}) (by simp) (by simp) (by simp [hx,hy,hz]) (by simp [hu,hv,hw]) (by simpa [mul_assoc] using he')
    exact congrArg (Multiset.map l) eq
  have hcard : B.toFinset.card=Nat.card (ZMod p)+1 := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]; exact h₁
  have h : ∃ B : Finset (ZMod m), B.card=Nat.card (ZMod p)+1 ∧ Strong B := ⟨_,hcard,hs⟩
  dsimp only [m] at h; rwa [Nat.card_zmod] at h

private theorem lift_strong {m : ℕ} (B : Finset (ZMod m)) (hs : Strong B)
    (a : ZMod m → ℕ) (o : ZMod m) (ho : ∀ x ∈ B, (a x : ZMod m)+o=x) :
    UniqueSums (B.image a) 3 := by
  intro s t h₁ h₂ sA tA e
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp h₁
  obtain ⟨u,v,w,rfl⟩ := Multiset.card_eq_three.mp h₂
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (sA x (by simp)); obtain ⟨y,hy,rfl⟩ := mem_image.mp (sA y (by simp)); obtain ⟨z,hz,rfl⟩ := mem_image.mp (sA z (by simp))
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (tA u (by simp)); obtain ⟨v,hv,rfl⟩ := mem_image.mp (tA v (by simp)); obtain ⟨w,hw,rfl⟩ := mem_image.mp (tA w (by simp))
  simp at e
  have eq : (a x:ZMod m)+(a y+a z)=(a u:ZMod m)+(a v+a w) := by simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod m) e
  apply congrArg (Multiset.map a) <| hs x hx y hy z hz u hu v hv w hw ?_
  linear_combination eq - ho x hx - ho y hy - ho z hz + ho u hu + ho v hv + ho w hw

/-- Cut immediately before a chosen residue. When its preceding `d` sites are empty
all representatives are in `[1,m-d]`. The test takes the lower and upper portions of
the circle separately to avoid assuming an integer input is modularly strong. -/
private theorem cut {m d j : ℕ} [NeZero m] (B : Finset (ZMod m)) (hs : Strong B) (hj : j < m)
    (h : ∀ x ∈ B, if x.val < j then x.val+d < j else x.val+d < j+m) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (m-d) ∧ A.card=B.card ∧ UniqueSums A 3 := by
  classical
  let a (x : ZMod m) := (if x.val < j then x.val + m else x.val) + 1 - j
  have ho (x : ZMod m) : (a x : ZMod m) + ((j : ZMod m)-1) = x := by
    by_cases hj' : x.val < j
    · have ht : j ≤ x.val + m + 1 := by omega
      simp [a,hj',Nat.cast_sub ht]
    · have ht : j ≤ x.val + 1 := by omega
      simp [a,hj',Nat.cast_sub ht]
  refine ⟨_,?_,card_image_of_injective _ (show Function.Injective a from fun x y e ↦ (ho x).symm.trans ((congrArg (fun n : ℕ ↦ (n:ZMod m) + (j-1 : ZMod m)) e).trans (ho y))),lift_strong B hs _ _ (fun x _ ↦ ho x)⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have he := h z hz
  by_cases ei : z.val < j <;> simp only [a,ei,if_true,if_false] at he ⊢ <;> apply mem_Icc.mpr <;> omega

/-- Every sufficiently large projective Singer line, even without choosing a
favourable discrete-log coordinate, has an ordinary crop below the prime cube
by more than any fixed multiple of `p`. -/
theorem eventually_cropped_prime (C : ℕ) : ∀ᶠ p : ℕ in Filter.atTop,
    p.Prime → ∃ A : Finset ℕ, A ⊆ Icc 1 (p^3-C*p) ∧ A.card=p+1 ∧ UniqueSums A 3 := by
  filter_upwards [GapTriples.eventually_largest_gap (C+4),Filter.eventually_ge_atTop (C+2)] with p hgap hp₀
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  let m := p^3+p^2+p+1
  let d := p^2+p+1+C*p
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  obtain ⟨B,hB,hs⟩ := projective_set p
  let P := B.image ZMod.val
  have hP : P.card=p+1 := (card_image_of_injective _ (ZMod.val_injective m)).trans hB
  let v := P.orderEmbOfFin hP
  let a (i : ℕ) : ℕ := if h : i < p+1 then v ⟨i,h⟩ else v ⟨p,by omega⟩ + (i-p)
  have av (i : Fin (p+1)) : a i.val = v i := by simp only [a,dif_pos i.isLt]
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases h : n+1 < p+1
    · rw [av ⟨n,by omega⟩, av ⟨n+1,h⟩]
      exact v.strictMono (by change n<n+1; omega)
    · by_cases h' : n=p
      · subst n; simp [a]
      · have e : ¬ n<p+1 := by omega
        simp only [a,dif_neg h,dif_neg e]; omega
  have amem {i} (hi : i ≤ p) : a i ∈ P := by
    rw [av ⟨i,by omega⟩]; apply orderEmbOfFin_mem
  have hindex (x : ZMod m) (hx : x ∈ B) : ∃ i ≤ p, a i = x.val := by
    obtain ⟨i,he⟩ := (show x.val ∈ Set.range v from by
      rw [show Set.range v = (P : Set ℕ) from P.range_orderEmbOfFin hP]; exact mem_image_of_mem _ hx)
    exact ⟨i.val,by have := i.isLt; omega,(av i).trans he⟩
  have small {i} (hi : i ≤ p) : a i < m := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (amem hi)
    exact e ▸ (ZMod.val_lt x)
  have hd' : m-d=p^3-C*p := by dsimp [m,d]; omega
  rw [← hd']
  by_cases isgap : ∃ i < p, d < a (i+1)-a i
  · obtain ⟨i,hi,ei⟩ := isgap
    obtain ⟨A,hA,hcard,hunique⟩ := cut B hs (j := a (i+1)) (d := d) (small (by omega)) (by
      intro x hx
      obtain ⟨j,hj,ej⟩ := hindex x hx
      by_cases e : x.val < a (i+1)
      · rw [if_pos e, ← ej]
        rw [← ej] at e
        have hj' := inc.lt_iff_lt.mp e
        have := inc.monotone (show j ≤ i by omega)
        omega
      · rw [if_neg e]; have := x.val_lt; omega)
    exact ⟨A,hA,hcard.trans hB,hunique⟩
  · push Not at isgap
    have hu : UniqueSums P 3 := lift_strong B hs ZMod.val 0 (by simp)
    have hg := hgap P a d hu inc (fun i hi ↦ amem hi) isgap
    have hseam : a p + d < a 0 + m := by
      have s0 := inc.monotone (Nat.zero_le p)
      dsimp [d,m] at hg ⊢
      have hh := Nat.sub_add_cancel s0
      nlinarith only [hg,hh,hp₀,sq_nonneg (p:ℤ)]
    obtain ⟨A,hA,hcard,hunique⟩ := cut B hs (j := a 0) (d := d) (small (by omega)) (by
      intro x hx
      obtain ⟨i,hi,ei⟩ := hindex x hx
      have lo : a 0 ≤ x.val := ei ▸ inc.monotone (Nat.zero_le _)
      have high : x.val ≤ a p := ei ▸ inc.monotone hi
      rw [if_neg lo.not_gt]; omega)
    exact ⟨A,hA,hcard.trans hB,hunique⟩

end Erdos241.SingerGap
