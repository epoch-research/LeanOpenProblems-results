import Submission.HeavyPairs
import Submission.HeavyRouting
/-!
# The heavy-path inverse theorem

A dense family of simple paths, rich at both ends and bounded on every proper
segment, forces a simultaneous clean routing. All constants are independent of
the size and minimum degree of the host graph.
-/
namespace TurEx
namespace Hvy
open Finset SimpleGraph
open scoped Classical

/-- The deletion cost of small prefix classes is negligible for large `d`;
the deletion cost of small endpoint classes is negligible for large `M`. -/
private theorem rich {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {n d K L M a b : ℕ} (hL : 0 < L) (deg : Degrees G d K)
    (hM : 4*a ≤ M) (hd : 4*b*L*K^(n+1) ≤ d) (A : Finset (Word W (n+2)))
    (ok : ∀ p ∈ A, p.ok G) (he : ∀ p ∈ A, M ≤ (fib A ends (ends p)).card)
    (hsize : Fintype.card W*d^(n+2) ≤ L*A.card) :
    ∃ S ⊆ A, Fintype.card W*d^(n+2) ≤ 2*L*S.card ∧
      (∀ p ∈ S, a ≤ (fib S ends (ends p)).card) ∧ (∀ p ∈ S, b ≤ (fib S pre (pre p)).card) := by
  classical
  obtain ⟨S,hS,hcost,hends,hpre⟩ := prune A ends pre a b
  refine ⟨S,hS,?_,hends,hpre⟩
  have h₁ : 4*(a*(A.image ends).card) ≤ A.card := calc
    _ = (A.image ends).card*(4*a) := by ring
    _ ≤ (A.image ends).card*M := by gcongr
    _ ≤ _ := lower ends fun xy h ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact he p hp
  have hcnt := all_count (G := G) (fun v ↦ (deg v).2) (A.image pre)
    (fun p hp ↦ by obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact pre_ok (ok q hq))
  have h₂ : 4*(b*(A.image pre).card) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ hL
    calc L*(4*(b*(A.image pre).card)) ≤ L*(4*(b*(Fintype.card W*(K*d)^(n+1)))) := by gcongr
         _ = (4*b*L*K^(n+1))*(Fintype.card W*d^(n+1)) := by rw [mul_pow]; ring
         _ ≤ d*(Fintype.card W*d^(n+1)) := by gcongr
         _ = Fintype.card W*d^(n+2) := by rw [pow_succ d (n+1)]; ring
         _ ≤ _ := hsize
  have hcost' : A.card ≤ S.card + a*(A.image ends).card + b*(A.image pre).card := by
    convert! hcost using 1; congr!
  have hh : A.card ≤ 2*S.card := by omega
  calc _ ≤ _ := hsize
       _ ≤ L*(2*S.card) := by gcongr
       _ = _ := by ring

end Hvy
open Hvy SimpleGraph Finset

/-- Heavy paths with bounded proper windows force a routing of any fixed
bipartite pattern at the prescribed length. -/
theorem heavy_routes : Heavy := by
  classical
  intro P h K j B L hK hj hjk hB hL
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  let m := budget P h
  let r := need P
  let c := 4*L*K^(n+1)
  let C := 2*c
  let T := 2*C*K*r + 1
  let R := 2*c*K*(m+2) + 1
  let N := m+1+(h+1)
  let cost := (n+3)*(B*B)
  let a := N*cost+1
  let b := N+3
  let M := 4*a + (T+R)*K^(n+1)*(4*L*K*B) + cost + 1
  let D := 4*b*L*K^(n+1) + 2*C*(2^T*r) + 1
  refine ⟨M,D,by dsimp only [M]; omega,?_⟩
  intro W _ _ G _ d hd deg A ok hb he hsize
  have hh (p) (hp : p ∈ A) : M ≤ (fib A ends (ends p)).card := by
    convert! he p hp using 2; ext; simp [fib]
  have hd' : 0 < d := by dsimp only [D] at hd; omega
  obtain ⟨S,hS,hbig,hend,hpre⟩ := Hvy.rich hL deg (a := a) (b := b)
    (by dsimp only [M]; omega) (by dsimp only [D] at hd; omega) A ok hh hsize
  have hok (p) (hp : p ∈ S) := ok p (hS hp)
  obtain ⟨z,x₀,Y,hz,hY,hy⟩ := first_hub hK hd' hL deg hS hok (hb (n+1) (by omega) (by omega)) hbig
  obtain ⟨F,hF,hFbig,hwords⟩ := tails_many (T := T) (R := R) hS hb hz.ne.symm hd' Y hY
    (fun y h ↦ ⟨(hy y h).1,(hy y h).2.1⟩) (by dsimp only [M,cost]; omega) hh
  let q := (h+1-(n+2))/2
  have hpar : n+2+2*q = h+1 ∨ n+2+2*q+1 = h+1 := by dsimp [q]; omega
  have hpad (x y : W) (hs : supported S x y) : Protected G (n+2+2*q) (m+1) x y :=
    pad hS hok hb (N := N) (fun p hp ↦ hend p hp) (fun p hp ↦ hpre p hp) q (m+1)
      (by dsimp [N,q]; omega) hs
  obtain ⟨w,hw,V,hV,hcol⟩ := candidates (m := m) (c := c) hpar (by dsimp [R]; omega) deg Y
    (fun p hp ↦ ok p (hF hp)) hwords hFbig (fun y h ↦ (hy y h).2.2) hpad
  let rel (x y : W) := x ≠ y → Protected G (h+1) m x y
  obtain ⟨U,hU,hu,Y',hY',hy',hrect⟩ := rectangle (G.neighborFinset z) V rel hV
    (C := C) (K := K) (r := r) (by dsimp only [T]; omega) (by dsimp only [T]; omega)
    ((G.card_neighborFinset_eq_degree _).le.trans (deg z).2) (by dsimp only [D] at hd; omega)
    (fun b h ↦ by convert! (hcol b h).2 using 3; ext; simp [rel])
  exact realize P h hw.symm U Y' hu hy' (fun x h ↦ (G.mem_neighborFinset ..).mp (hU h))
    (fun b h ↦ (hcol b (hY' h)).1) hrect

end TurEx
