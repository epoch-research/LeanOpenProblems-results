import FormalConjecturesUtil

/-! # Elementary restricted-sumset Balog-Szemerédi-Gowers inequality. -/
namespace Erdos101.Additive
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma card_filter_prod {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun e => P e.1 e.2).card = ∑ x ∈ s, (t.filter (P x)).card := by
  simp only [Finset.card_filter, Finset.sum_product]

private lemma bsg_high {β : Type*} (B : Finset β) (d : β → ℕ) {n K : ℕ} (hn : 0 < n)
    (hB : B.card ≤ n) (hd : ∀ b ∈ B, d b ≤ n) (hedge : n*n ≤ K*∑ b ∈ B, d b) :
    n ≤ 2*K*(B.filter fun b => n ≤ 2*K*d b).card := by
  classical
  let H := B.filter fun b => n ≤ 2*K*d b
  have hhs : H ⊆ B := filter_subset _ _
  have hs : 2*K * ∑ b ∈ B, d b ≤ 2*K * (H.card*n) + n*n := by
    rw [←sum_sdiff hhs, Nat.mul_add]
    rw [add_comm (2*K*∑ b ∈ B \ H, _)]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      exact (sum_le_sum (fun b hb => hd b (hhs hb))).trans_eq (by simp)
    · rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _b ∈ B\H, n := by
          apply sum_le_sum
          intro b hb
          obtain ⟨hb,hnH⟩ := mem_sdiff.mp hb
          exact le_of_not_ge (by simpa [H,hb] using hnH)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right n ((card_le_card sdiff_subset).trans hB)
  change n ≤ 2*K*H.card
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  nlinarith only [hs, hedge]

private lemma bsg_get_seed {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    {n K T : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : T = 256*K^3)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hedge : n*n ≤ K * ∑ b ∈ B, (A.filter fun a => P a b).card) :
    ∃ b ∈ B, let S := A.filter fun a => P a b
             n ≤ 2*K*S.card ∧
             32*((S×ˢ S).filter (fun e => T*(B.filter fun j => P e.1 j ∧ P e.2 j).card < n)).card ≤ S.card^2 := by
  classical
  let S := fun b => A.filter fun a => P a b
  let N := fun x y => B.filter fun b => P x b ∧ P y b
  let bad := fun x y => T*(N x y).card < n
  let R := fun b => ((S b ×ˢ S b).filter fun e => bad e.1 e.2).card
  let H := B.filter fun b => n ≤ 2*K*(S b).card
  have hh : n ≤ 2*K*H.card := bsg_high B _ hn hB (fun b _ => (card_filter_le ..).trans hA) hedge
  have hh0 : H.Nonempty := card_pos.mp (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hh; omega)
  let D := (A×ˢ A).filter fun e => bad e.1 e.2
  have hcont (b) : ((S b ×ˢ S b).filter fun e => bad e.1 e.2) = D.filter (fun e => P e.1 b ∧ P e.2 b) := by
    ext ⟨x,y⟩; simp [S,D,and_assoc,and_left_comm,and_comm]
  have hsum : T * ∑ b ∈ H, R b ≤ n^3 := by
    calc
      _ ≤ T * ∑ b ∈ B, R b := by
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (show H ⊆ B from filter_subset _ _))
      _ = T * ∑ e ∈ D, (N e.1 e.2).card := by
        congr 1
        unfold R; simp_rw [hcont]
        simp only [N,card_filter]; rw [sum_comm]
      _ = ∑ e ∈ D, T*(N e.1 e.2).card := mul_sum ..
      _ ≤ ∑ _e ∈ D, n := sum_le_sum (fun e he => le_of_lt (mem_filter.mp he).2)
      _ ≤ _ := by
        have hd : D.card ≤ n*n := (card_filter_le ..).trans (by simpa using Nat.mul_le_mul hA hA)
        simpa [pow_succ] using Nat.mul_le_mul_right n hd
  have hsel : ∃ b ∈ H, 32*R b ≤ (S b).card^2 := by
    by_contra! h
    have h1 : H.card*n^2 < 128*K^2*(∑ b ∈ H, R b) := by
      rw [Finset.mul_sum,← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_lt_sum_of_nonempty hh0
      intro b hb
      have hlarge := (mem_filter.mp hb).2
      change n ≤ 2*K*(S b).card at hlarge
      calc
        _ ≤ (2*K*(S b).card)^2 := Nat.pow_le_pow_left hlarge _
        _ = (4*K^2)*(S b).card^2 := by ring
        _ < _ := (Nat.mul_lt_mul_of_pos_left (h b hb) (show 0 < 4*K^2 by positivity)).trans_eq (by ring)
    have h2 : n^3 < (2*K)*(128*K^2*(∑ b ∈ H, R b)) := by
      calc _ ≤ (2*K*H.card)*n^2 := (show n^3 = n*n^2 by ring).trans_le (Nat.mul_le_mul_right _ hh)
           _ = (2*K)*(H.card*n^2) := by ring
           _ < _ := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    rw [hT] at hsum
    nlinarith only [hsum,h2]
  obtain ⟨b,hb,hr⟩ := hsel
  exact ⟨b, (mem_filter.mp hb).1,(mem_filter.mp hb).2,hr⟩

private lemma bsg_refine {α : Type*} [DecidableEq α] (S : Finset α)
    (q : α → α → Prop) [∀ x y, Decidable (q x y)] (hpos : 0 < S.card)
    (hbad : 32*((S×ˢ S).filter fun e => q e.1 e.2).card ≤ S.card^2) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ x ∈ U, ∀ y ∈ U,
      S.card ≤ 2*(S.filter fun z => ¬ q x z ∧ ¬ q y z).card := by
  classical
  let V := fun x => S.filter (q x)
  let U := S.filter fun x => 4*(V x).card ≤ S.card
  have hsub : U ⊆ S := filter_subset _ _
  refine ⟨U,hsub,?_,?_⟩
  · have hR : (S\U).card*S.card ≤ 4*∑ x ∈ S, (V x).card := by
      calc
        _ = ∑ _x ∈ S\U, S.card := by simp
        _ ≤ ∑ x ∈ S\U, 4*(V x).card := by
          apply sum_le_sum; intro x hx
          obtain ⟨hx,hu⟩ := mem_sdiff.mp hx
          exact le_of_lt (by simpa [U,hx] using hu)
        _ = 4*∑ x ∈ S\U, (V x).card := (mul_sum ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
    rw [card_filter_prod] at hbad
    change 32*∑ x ∈ S, (V x).card ≤ _ at hbad
    have he : (S\U).card + U.card = S.card := card_sdiff_add_card_eq_card hsub
    apply Nat.le_of_mul_le_mul_right (c := S.card) _ hpos
    nlinarith only [hbad,hR,congrArg (· * S.card) he]
  · intro x hx y hy
    have hxy := (mem_filter.mp hx).2
    have hyy := (mem_filter.mp hy).2
    let Z := S.filter fun z => ¬ q x z ∧ ¬ q y z
    have hsub' : S ⊆ Z ∪ V x ∪ V y := by intro z hz; by_cases h : q x z <;> by_cases h' : q y z <;> simp [Z,V,h,h',hz]
    have hc : S.card ≤ Z.card + (V x).card + (V y).card := calc
      _ ≤ _ := card_le_card hsub'
      _ ≤ (Z ∪ V x).card + (V y).card := card_union_le ..
      _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
    change S.card ≤ 2*Z.card
    change 4 * (V x).card ≤ S.card at hxy
    change 4 * (V y).card ≤ S.card at hyy
    omega

/-- A weak restricted sumset BSG bound. -/
lemma subset_small_diff_of_dense_sum {n K : ℕ} (A B C : Finset G) (hn : 0 < n) (hK : 0 < K)
    (hA : A.card ≤ n) (hB : B.card ≤ n) (hC : C.card ≤ n)
    (hE : n^2 ≤ K*∑ b ∈ B, (A.filter fun a => a+b ∈ C).card) :
    ∃ U ⊆ A, n ≤ 4*K*U.card ∧ (U-U).card ≤ (16*K^2*(256*K^3)^2)*U.card := by
  classical
  let T := 256*K^3
  let P (a b : G) := a+b ∈ C
  let N := fun x z => B.filter fun b => P x b ∧ P z b
  let bad := fun x z => T*(N x z).card < n
  obtain ⟨b, hb, hseed⟩ := bsg_get_seed A B P hn hK (T := T) rfl hA hB (by simpa [sq,P] using hE)
  let S := A.filter fun x => P x b
  obtain ⟨hs1,hs2⟩ := hseed
  change n ≤ 2*K*S.card at hs1
  have hspos : 0 < S.card := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hs1; omega
  obtain ⟨U,hUS,hUc,hZ⟩ := bsg_refine S bad hspos hs2
  have hUn : n ≤ 4*K*U.card := calc
    _ ≤ 2*K*S.card := hs1
    _ ≤ 2*K*(2*U.card) := Nat.mul_le_mul_left _ hUc
    _ = _ := by ring
  refine ⟨U,hUS.trans (filter_subset _ _),hUn,?_⟩
  let E := (C×ˢ C)×ˢ (C×ˢ C)
  let d (e : (G×G)×G×G) := e.1.1 - e.1.2 + e.2.1 - e.2.2
  let F (s) := E.filter fun e => d e = s
  have hcount (s) (hs : s ∈ U-U) : n^3 ≤ (4*K*T^2)*(F s).card := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hs
    let Z := S.filter fun z => ¬bad x z ∧ ¬bad y z
    have hzbound : n ≤ 4*K*Z.card := calc
      _ ≤ 2*K*S.card := hs1
      _ ≤ 2*K*(2*Z.card) := Nat.mul_le_mul_left _ (hZ x hx y hy)
      _ = _ := by ring
    let g (e : (G×G)×G×G) := e.1.2 - (e.1.1 - x)
    have hz (z) (hz : z ∈ Z) : n^2 ≤ T^2*((F (x-y)).filter (fun e => g e = z)).card := by
      obtain ⟨hxz,hyz⟩ := (mem_filter.mp hz).2
      have hnx : n ≤ T * (N x z).card := le_of_not_gt hxz
      have hny : n ≤ T * (N y z).card := le_of_not_gt hyz
      let f (p : G×G) := ((x+p.1,z+p.1),(z+p.2,y+p.2))
      have hf : Set.MapsTo f (↑(N x z ×ˢ N y z)) (↑((F (x-y)).filter (fun e => g e = z))) := by
        rintro ⟨u,v⟩ huv
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        obtain ⟨hu1,hu2⟩ := (mem_filter.mp hu).2
        obtain ⟨hv1,hv2⟩ := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu1,hu2⟩,mem_product.mpr ⟨hv2,hv1⟩⟩,?_⟩,?_⟩
        · dsimp [d,f]; abel
        · dsimp [g,f]; abel
      have hinj : Function.Injective f := by
        intro p q h
        exact Prod.ext (add_left_cancel (congrArg (fun e : (G×G)×G×G => e.1.1) h))
          (add_left_cancel (congrArg (fun e : (G×G)×G×G => e.2.1) h))
      calc
        _ ≤ (T*(N x z).card)*(T*(N y z).card) := by simpa [sq] using Nat.mul_le_mul hnx hny
        _ = T^2*(N x z ×ˢ N y z).card := by rw [card_product]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card_of_injOn f hf hinj.injOn)
    have hzsum : Z.card*n^2 ≤ T^2*(F (x-y)).card := by
      calc _ = ∑ _z ∈ Z, n^2 := by simp
           _ ≤ ∑ z ∈ Z, T^2*((F (x-y)).filter (fun e => g e = z)).card := sum_le_sum hz
           _ = T^2 * _ := (mul_sum ..).symm
           _ ≤ _ := by
             apply Nat.mul_le_mul_left
             rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..
    calc n^3 = n*n^2 := by ring
         _ ≤ (4*K*Z.card)*n^2 := Nat.mul_le_mul_right _ hzbound
         _ = 4*K*(Z.card*n^2) := by ring
         _ ≤ 4*K*(T^2*(F (x-y)).card) := Nat.mul_le_mul_left _ hzsum
         _ = _ := by ring
  have hd : (U-U).card*n^3 ≤ (4*K*T^2)*n^4 := calc
    _ = ∑ _s ∈ U-U, n^3 := by simp
    _ ≤ ∑ s ∈ U-U, (4*K*T^2)*(F s).card := sum_le_sum hcount
    _ = _ := (mul_sum ..).symm
    _ ≤ (4*K*T^2)*E.card := by
      apply Nat.mul_le_mul_left
      unfold F; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      simp only [E,card_product]
      grw [hC]; ring_nf; rfl
  have hd' : (U-U).card ≤ (4*K*T^2)*n := by
    apply Nat.le_of_mul_le_mul_right (c := n^3) _ (pow_pos hn _)
    exact hd.trans_eq (by ring)
  calc
    _ ≤ (4*K*T^2)*n := hd'
    _ ≤ (4*K*T^2)*(4*K*U.card) := Nat.mul_le_mul_left _ hUn
    _ = _ := by dsimp [T]; ring

end Erdos101.Additive
