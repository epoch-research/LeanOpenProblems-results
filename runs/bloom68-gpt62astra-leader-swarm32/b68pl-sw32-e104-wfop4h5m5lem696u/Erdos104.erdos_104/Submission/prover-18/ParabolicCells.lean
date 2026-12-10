import FormalConjecturesUtil

/-! # Enhanced tangency records

A true contact of a line and a translate of a fixed parabola contains two independent
pieces of unary data. Recording *both*, the complete tangent child (including the
ordinate) is an edge of a rectangle-free bipartite graph, even over a non-real field.
Consequently the total number of tiny children costs only `O(n^(3/2))` times a cutoff.
-/
noncomputable section
open scoped Classical
namespace Erdos104.ParabolicCells
open Finset
variable {F U V E I J K : Type*}

/-- Four corners require at least one coordinate repetition. -/
def NoBox (R : U → V → Prop) : Prop :=
  ∀ i i' j j', R i j → R i j' → R i' j → R i' j' → i=i' ∨ j=j'

theorem NoBox.mono {P R : U → V → Prop} (h : NoBox R) (hp : ∀ i j, P i j → R i j) : NoBox P :=
  fun i k j l a b c d ↦ h i k j l (hp _ _ a) (hp _ _ b) (hp _ _ c) (hp _ _ d)

def adj [Field F] (κ : F) (b c : F × F) : Prop := 4*(b.2+c.2)=κ*(b.1+c.1)^2

/-- A parabola over a characteristic-zero field is Sidon. -/
theorem parabola_nobox [Field F] [CharZero F] {κ : F} (hk : κ ≠ 0) : NoBox (adj κ) := by
  rintro ⟨b,h⟩ ⟨b',h'⟩ ⟨c,k⟩ ⟨c',k'⟩ h00 h01 h10 h11
  dsimp [adj] at h00 h01 h10 h11
  have e : (2*κ)*((b-b')*(c-c'))=0 := by linear_combination -h00+h01+h10-h11
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) hk)) with H|H
  · obtain rfl := sub_eq_zero.mp H
    left; congr 1; linear_combination (h00-h10)/4
  · obtain rfl := sub_eq_zero.mp H
    right; congr 1; linear_combination (h00-h01)/4

/-- A roster of tangent marks. `M` is the parent (possibly with defects); `T` only
keeps the tangent marks. `ord` is the true normalized ordinate, common to both scores. -/
structure Chart (F I J K E : Type*) [Field F] where
  M : Finset E
  T : Finset E
  sub : T ⊆ M
  a : E → I
  b : E → J
  c : E → K
  ξ : I → F
  u : J → F
  v : K → F
  h : J → F
  k : K → F
  ord : E → F
  κ : F
  κ_ne : κ ≠ 0
  tangent : ∀ e∈T, u (b e) + v (c e) = 2*ξ (a e)
  left_score : ∀ e∈T, ord e = h (b e)+κ*u (b e)*ξ (a e)
  right_score : ∀ e∈T, ord e = k (c e)-κ*v (c e)*ξ (a e)+κ*(ξ (a e))^2

namespace Chart
variable [Field F] [CharZero F] (D : Chart F I J K E)
abbrev X (i : I) := (2*D.ξ i,D.κ*(D.ξ i)^2)
abbrev Y (j : J) := (D.u j,-D.h j)
abbrev Z (k : K) := (D.v k,D.k k)
abbrev key (e : E) := (D.Y (D.b e),D.Z (D.c e))
abbrev pos (e : E) := (D.ξ (D.a e),D.ord e,D.u (D.b e),D.v (D.c e))

theorem relation {e} (he : e∈D.T) : D.Y (D.b e) + D.Z (D.c e) = D.X (D.a e) := by
  apply Prod.ext (D.tangent e he); change -D.h (D.b e) + D.k (D.c e) = _
  linear_combination (D.left_score e he)-(D.right_score e he)+ D.κ*D.ξ (D.a e)*(D.tangent e he)

theorem adjacent {e} (he : e∈D.T) : adj D.κ (D.key e).1 (D.key e).2 := by
  have hh := congrArg Prod.snd (D.relation he)
  change -D.h (D.b e) + D.k (D.c e) = D.κ*(D.ξ (D.a e))^2 at hh
  change 4*(-D.h (D.b e)+D.k (D.c e))=D.κ*(D.u (D.b e)+D.v (D.c e))^2
  rw [hh,D.tangent e he]; ring

/-- Enhanced keys partition by all four actual geometric child data. -/
theorem key_iff {e f} (he : e∈D.T) (hf : f∈D.T) : D.key e = D.key f ↔ D.pos e = D.pos f := by
  simp only [key,Y,Z,pos,Prod.mk.injEq,neg_inj]
  constructor
  · rintro ⟨⟨hu,hh⟩,hv,hk⟩
    have hξ : D.ξ (D.a e)=D.ξ (D.a f) := by linear_combination -(D.tangent e he)/2+(D.tangent f hf)/2+hu/2+hv/2
    exact ⟨hξ,by rw [D.left_score e he,D.left_score f hf,hξ,hu,hh],hu,hv⟩
  · rintro ⟨hx,hy,hu,hv⟩
    have hb := D.left_score e he; rw [hx,hy,hu] at hb
    have hc := D.right_score e he; rw [hx,hy,hv] at hc
    exact ⟨⟨hu,by linear_combination D.left_score f hf-hb⟩,hv,by linear_combination D.right_score f hf-hc⟩

theorem noBox [DecidableEq F] : NoBox (fun y z ↦ (y,z)∈D.T.image D.key) :=
  (parabola_nobox D.κ_ne).mono (fun y z h ↦ by obtain ⟨e,he,h⟩ := mem_image.mp h; have ht := D.adjacent he; rwa [h] at ht)
end Chart

/-- Elementary rectangle-free edge count by two ordered stars. -/
theorem count_sq [DecidableEq U] [DecidableEq V] (P : Finset (U×V)) (S : Finset U) (T : Finset V)
    (hn : NoBox (fun y z ↦ (y,z) ∈ P)) (hsub : P ⊆ S ×ˢ T) :
    P.card^2 ≤ T.card * (S.card^2 + S.card*T.card) := by
  classical
  let w (i : U) (j : V) : ℕ := if (i,j) ∈ P then 1 else 0
  have hpair (i k : U) : ∑ j ∈ T, w i j * w k j ≤ 1 + (if i=k then T.card else 0) := by
    have he : (∑ j ∈ T, w i j * w k j) = (T.filter fun j ↦ (i,j)∈P ∧ (k,j)∈P).card := by
      rw [card_eq_sum_ones, sum_filter]; apply sum_congr rfl; intro j _
      by_cases h : (i,j)∈P <;> by_cases h' : (k,j)∈P <;> simp [w,h,h']
    rw [he]; by_cases h : i=k
    · exact (card_filter_le ..).trans (by simp [h])
    · simp only [h,if_false,add_zero]; apply card_le_one_iff.mpr
      intro j j' hj hj'
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hj; obtain ⟨_,h3,h4⟩ := mem_filter.mp hj'
      exact (hn i k j j' h1 h3 h2 h4).resolve_left h
  have hcard : P.card = ∑ j∈T, ∑ i∈S, w i j := by
    calc
      _ = ((S ×ˢ T).filter (·∈P)).card := by congr 1; ext p; exact ⟨fun h ↦ mem_filter.mpr ⟨hsub h,h⟩, fun h ↦ (mem_filter.mp h).2⟩
      _ = ∑ p∈S ×ˢ T, w p.1 p.2 := by rw [card_eq_sum_ones,sum_filter]
      _ = _ := by rw [sum_product,sum_comm]
  calc
    _ = (∑ j∈T, ∑ i∈S, w i j)^2 := congrArg (·^2) hcard
    _ ≤ T.card * ∑ j∈T, (∑ i∈S,w i j)^2 := sq_sum_le_card_mul_sum_sq
    _ = T.card * ∑ i∈S, ∑ k∈S, ∑ j∈T,w i j*w k j := by
      congr 1
      simp only [sq,sum_mul,mul_sum]; rw [sum_comm (s := T) (t := S)]
      apply sum_congr rfl; intro i _; rw [sum_comm]
      simp only [Nat.mul_comm]
    _ ≤ T.card * ∑ i∈S, ∑ k∈S, (1 + if i=k then T.card else 0) := by gcongr with i hi k hk; exact hpair i k
    _ = _ := by simp [sum_add_distrib,sq,Nat.mul_add]

/-- Every occupied small cell pays for at most `L` marks; its two class projections
are drawn from lists of size `n`. Uniform cutoff independent even of pair multiplicities. -/
theorem small [DecidableEq U] [DecidableEq V] (R : Finset E) (f : E→U×V) (S : Finset U) (T : Finset V)
    (hn : NoBox (fun y z ↦ (y,z)∈R.image f)) (hm : R.image f ⊆ S×ˢT) (n h L : ℕ)
    (hS : S.card≤n) (hT : T.card≤n) (hN : 2*(h*L)^2≤n) :
    h*(R.filter (fun e ↦ (R.filter (fun t ↦ f t=f e)).card≤L)).card ≤ n^2 := by
  let P := R.image f
  let A := R.filter fun e ↦ (R.filter (fun t ↦ f t=f e)).card≤L
  have hc : A.card ≤ P.card*L := by
    rw [card_eq_sum_card_fiberwise (s := A) (t := P) (f := f) (fun e he ↦ mem_image_of_mem _ (mem_filter.mp he).1)]
    calc
      _ ≤ ∑ _p ∈ P, L := by
        apply sum_le_sum; intro p _; by_cases hp : (A.filter (fun e ↦ f e=p)).Nonempty
        · obtain ⟨e,he⟩ := hp; obtain ⟨hae,rfl⟩ := mem_filter.mp he
          exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (mem_filter.mp hae).2
        · simp [not_nonempty_iff_eq_empty.mp hp]
      _ = _ := by simp
  have h1 := count_sq P S T hn hm
  have h2 : P.card^2 ≤ n*(n^2+n*n) := by grw [h1,hS,hT]
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (h*A.card)^2 ≤ (h*L)^2*P.card^2 := by grw [hc]; ring_nf; rfl
    _ ≤ (h*L)^2*(n*(n^2+n*n)) := Nat.mul_le_mul_left _ h2
    _ = (2*(h*L)^2)*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ hN
    _ = (n^2)^2 := by ring
end Erdos104.ParabolicCells
