import Submission.Proof.GuideTransfer

/-! Finite robust amplification using the prime-cycle mask library and independent column shifts. -/

namespace Erdos138.Bootstrap

open Finset FiberTransfer OrdinaryGain Guide

def Margin (L k r : ℕ) (f : ℕ → Fin 2) : Prop := ∀ a d, Fits L k a d → ∀ c : Fin 2,
  r ≤ (univ.filter (fun j : Fin k ↦ f (a+j.val*d) ≠ c)).card

private theorem delta_low {k t : ℕ} (u v : Fin k → Fin 2)
    (H : (univ.filter (fun j ↦ u j ≠ v j)).card ≤ t) : (fun j ↦ u j - v j) ∈ low k t := by
  classical
  apply mem_filter.mpr; refine ⟨mem_univ _, (card_le_card ?_).trans H⟩
  intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  have he : u j - v j = 1 := (mem_filter.mp hj).2
  intro h; rw [h,sub_self] at he; exact zero_ne_one he

private theorem idx_fits {p N L S n : ℕ} (s : ZMod p → Fin S) (hspan : S+N/p ≤ L) (hn : n ≤ N) :
    idx s n ∈ Icc 1 L := by
  have ho := (s (n:ZMod p)).isLt
  have := Nat.div_le_div_right (c:=p) hn
  exact mem_Icc.mpr ⟨(Nat.le_add_right 1 _).trans (Nat.le_add_right _ _),by dsimp [idx]; omega⟩

private theorem floor_lift (a d j : ℕ) {p : ℕ} (hp : 0<p) :
    (a+j*d)/p = (a%p+j*(d%p))/p + a/p + j*(d/p) := by
  have he : a+j*d = (a%p+j*(d%p))+p*(a/p+j*(d/p)) := calc
    _ = (a%p+p*(a/p))+j*(d%p+p*(d/p)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring
  rw [he,Nat.add_mul_div_left _ _ hp]; omega

/-- The ordinary margin at least `rV` in a vertical fiber and the extra root-ball
radius `rH` on nonvertical rows give an ordinary output margin `min rV rH`. -/
theorem finite_robust_lift {p k N L S t rV rH B : ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hkp : k ≤ p) (ht : t ≤ k)
    (g h : ℕ → Fin 2) (hg : Margin L k rV g) (hS : 0 < S) (hspan : S + N/p ≤ L)
    (lib : ∀ w : Fin k → ℕ, (Skew h w).card ≤ B)
    (errRoom : N^2*2^k*(err L g h).card^t < S^t)
    (maskRoom : 4*p*k^2*(2*B*(low k t).card*(low k rH).card) ≤ 2^k) :
    ∃ F : ℕ → Fin 2, Margin N k (min rV rH) F := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,htrack⟩ := offsets_track hp hk hkp ht g h hS hspan errRoom
  let w (x y : ZMod p) (j : Fin k) := 1+(s (x+(j.val:ZMod p)*y)).val+(x.val+j.val*y.val)/p
  let T (x y : ZMod p) := (((univ : Finset (Fin 2)) ×ˢ Skew h (w x y)) ×ˢ low k t) ×ˢ low k rH
  let pack (z : ((Fin 2 × (Fin k → Fin 2)) × (Fin k → Fin 2)) × (Fin k → Fin 2)) (j : Fin k) :=
    z.1.1.1 - (z.1.1.2 j + z.1.2 j) + z.2 j
  let Lib (x y : ZMod p) := (T x y).image pack
  have hcount (x y : ZMod p) (_hy : y≠0) : (Lib x y).card ≤ 2*B*(low k t).card*(low k rH).card := calc
    _ ≤ (T x y).card := card_image_le
    _ = 2*(Skew h (w x y)).card*(low k t).card*(low k rH).card := by simp [T]
    _ ≤ _ := by gcongr; exact lib _
  obtain ⟨root,hroot⟩ := avoid_cyclic_library hp hk hkp Lib hcount maskRoom
  let F (n : ℕ) := root (n:ZMod p) + g (idx s n)
  refine ⟨F,?_⟩; intro a d hfit c
  by_cases hdiv : p ∣ d
  · obtain ⟨v,rfl⟩ := hdiv
    have hv := Nat.pos_of_mul_pos_left hfit.1
    have hr (j : Fin k) : ((a+j.val*(p*v):ℕ):ZMod p)=(a:ZMod p) := by simp
    have hid (j : Fin k) : idx s (a+j.val*(p*v))=idx s a + j.val*v := by
      dsimp only [idx]; rw [hr, mul_left_comm (j:ℕ) p v,Nat.add_mul_div_left _ _ hp.pos]; omega
    have hfit' : Fits L k (idx s a) v := ⟨hv,fun j ↦ by rw [←hid]; exact idx_fits s hspan (mem_Icc.mp (hfit.2 j)).2⟩
    apply (min_le_left rV rH).trans ((hg _ _ hfit' (c-root (a:ZMod p))).trans (card_le_card ?_))
    intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    intro he; apply (mem_filter.mp hj).2
    change root ((a+j.val*(p*v):ℕ):ZMod p) + g (idx s (a+j.val*(p*v))) = c at he
    rw [hr,hid] at he; rw [←he]; abel
  · let n (j : Fin k) := a+j.val*d
    let x := (a:ZMod p)
    let y := (d:ZMod p)
    have hy : y≠0 := (ZMod.natCast_eq_zero_iff d p).not.mpr hdiv
    have hResid (j : Fin k) : ((n j:ℕ):ZMod p)=x+(j.val:ZMod p)*y := by simp [n,x,y]
    let v (j : Fin k) := h (idx s (n j))
    let e (j : Fin k) := g (idx s (n j)) - v j
    let z (j : Fin k) := F (n j) - c
    have hV : v ∈ Skew h (w x y) := by
      apply mem_filter.mpr; refine ⟨mem_univ _,a/p,d/p,fun j ↦ ?_⟩
      dsimp only [v,idx,w]; rw [hResid]; dsimp only [x,y,n]
      rw [ZMod.val_natCast,ZMod.val_natCast,floor_lift a d j.val hp.pos]; congr 1; omega
    have hE : e ∈ low k t := delta_low _ _ (htrack a d hfit hdiv).le
    by_contra! hsmall
    have hz : z ∈ low k rH := delta_low _ _ (hsmall.le.trans (min_le_right rV rH))
    let R (j : Fin k) := root (x+(j.val:ZMod p)*y)
    have hR : R ∈ Lib x y := by
      apply mem_image.mpr; refine ⟨(((c,v),e),z),?_,?_⟩
      · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,hV⟩,hE⟩,hz⟩
      · funext j; dsimp only [pack,R,e,z,F]; rw [hResid]; abel
    exact hroot x y hy R hR (fun _ ↦ rfl)

end Erdos138.Bootstrap
