import Submission.RouteLayoutClean

/-! # A clean global routing layout

At the square-root degree scale, uniformly large local anchor and port pools
contain a clean rectangle of every fixed size, with a common column pivot.
-/
namespace Erdos713.Routing
open Finset Filter LayoutProof
set_option backward.isDefEq.respectTransparency false

universe u v w

/-- Choose an anchor at every center of `X` and a globally injective layout of
`A` rows and `B` columns. The threshold for `d` depends only on the two index
types and the fixed degree and density constants, not on the host graph. -/
theorem exists_layout (A : Type v) (B : Type w) [Fintype A] [Fintype B]
    (D c : ℕ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) (X : Finset W) (P : W → Finset W) (Pool : W → W → Finset W),
      d^2 ≤ Fintype.card W → Fintype.card W ≤ 4*d^2 → Fintype.card W ≤ c*X.card →
      (∀ x, (Nbh H x).card ≤ D*d) →
      (∀ x ∈ X, d ≤ c*(P x).card ∧ P x ⊆ Nbh H x ∧
        ∀ p ∈ P x, d ≤ c*(Pool x p).card ∧ Pool x p ⊆ Nbh H x ∧ p ∉ Pool x p) →
      ∃ p : W → W, (∀ x ∈ X, p x ∈ P x) ∧ Nonempty (Layout A B X p (fun x ↦ Pool x (p x))) := by
  classical
  let a := Fintype.card A
  let b := Fintype.card B
  let K := cutoff A B
  let q := c*(2*(1+c*D))
  let E := edgeDen q c K
  let Q := keep E a
  let m := Env.packDen Q c a b
  let M := 2*massDen q c + 2*m
  have hq : 0 < q := by dsimp [q]; positivity
  have hK : 0 < K := by dsimp [K,cutoff]; positivity
  have hE : 0 < E := by dsimp [E,edgeDen,massDen]; positivity
  obtain ⟨n,rich⟩ := Env.rich_bound A B D M
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop (4*E*(2+a*3)*(D+1)), eventually_ge_atTop (2*Q*c*(a*(D+1))*D),
    eventually_gt_atTop (2*m*K*(4*(2+a)*(D+1)))] with d hn hd hrows hforbid hcoll
  intro W _ _ H X P Pool dn nD nx cap pools
  obtain ⟨p,hp,S,hSX,hM,sep⟩ := match_anchors hd H X P cap (fun x hx ↦ ⟨(pools x hx).1,(pools x hx).2.1⟩)
  let L : Env W := {
    H := H, X := S, p := p, U := fun x ↦ Pool x (p x)
    anc := fun x hx ↦ mem_Nbh.mp ((pools x (hSX hx)).2.1 (hp x (hSX hx)))
    near := fun x hx ↦ ((pools x (hSX hx)).2.2 _ (hp x (hSX hx))).2.1
    exc := fun x hx ↦ ((pools x (hSX hx)).2.2 _ (hp x (hSX hx))).2.2
    sep := sep }
  have size : d^2 ≤ q*L.X.card := (dn.trans (nx.trans (Nat.mul_le_mul_left c hM))).trans_eq (mul_assoc ..).symm
  have big (x : W) (hx : x ∈ L.X) : d ≤ c*(L.U x).card := ((pools x (hSX hx)).2.2 _ (hp x (hSX hx))).1
  have goal : L.Goal A B := by
    by_contra free
    let wt := ∑ v : W, (pairs (L.star L.X v) (fun x y ↦ K ≤ L.k x y)).card
    have hwt : M*wt ≤ d^4 := rich d hn L nD cap free
    have small₁ : 2*massDen q c*wt ≤ d^4 := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hwt
    have small₂ : 2*m*wt ≤ d^4 := (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hwt
    have hedge := L.many_meeting hd nD cap big size small₁
    obtain ⟨R,hR,hr,C,hC,hc',clean⟩ := L.clean_rows a hd hE nD cap hedge hrows
    exact free (L.pack_clean A B hd nD cap big hR hC hr hc' clean (by rw [hr]; exact hforbid)
      (by rw [hr]; exact hcoll) (by rw [hr]; exact small₂))
  obtain ⟨layout⟩ := goal
  exact ⟨p,hp,⟨{ layout with row_mem := fun i ↦ hSX (layout.row_mem i), col_mem := fun j ↦ hSX (layout.col_mem j) }⟩⟩

end Erdos713.Routing
