import FormalConjecturesUtil

/-! Finite annulus packing in doubling metric spaces, specialised to complex labels. -/

namespace Erdos101.AnnPack25
open Finset Metric
variable {X : Type*} [MetricSpace X]

/-- Closed annular test; inner radius zero is allowed (a closed ball). -/
structure Ring (X : Type*) where
  center : X
  inner : ℝ
  outer : ℝ

def Ring.region (a : Ring X) (t : ℝ) : Set X :=
  {p | a.inner ≤ t * dist p a.center ∧ dist p a.center ≤ t * a.outer}

noncomputable def ballPts (P : Finset X) (x : X) (s : ℝ) : Finset X :=
  P.filter fun p => dist p x ≤ s

noncomputable def ringPts (P : Finset X) (a : Ring X) : Finset X := by
  classical exact P.filter (· ∈ a.region 1)

def hole (A : ℝ) (h : X × ℝ) : Set X := {x | dist x h.1 ≤ A*h.2}

private structure Budget (c : ℝ) where
  b : ℝ
  d : ℝ
  A : ℝ
  L : ℝ
  hc : 1 ≤ c
  hb : 2*c ≤ b
  hd : 2*(b+c*(b+1)) ≤ d
  hA : 2*d ≤ A
  hL : 2*A*c < L

private theorem Budget.props {c : ℝ} (B : Budget c) :
    0 ≤ c ∧ 0 ≤ B.b ∧ B.b ≤ B.d ∧ 0 ≤ B.d ∧ B.d ≤ B.A ∧ 0 < B.A ∧
    2*B.A ≤ B.L ∧ 1 ≤ B.L := by
  obtain ⟨b,d,A,L,hc,hb,hd,hA,hL⟩ := B
  dsimp at *
  have ht : 0 ≤ c*(b+1) := mul_nonneg (by linarith) (by linarith)
  have hd' : 4 ≤ d := by linarith
  have hv : 2*A ≤ 2*A*c := le_mul_of_one_le_right (by linarith) hc
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private def budget (c : ℝ) (hc : 1 ≤ c) : Budget c :=
  let b := 2*c
  let d := 2*(b+c*(b+1))
  let A := 2*d
  ⟨b,d,A,2*A*c+1,hc,le_rfl,le_rfl,le_rfl,by linarith⟩

private def Safe (P : Finset X) (H : Finset (X×ℝ)) (L : ℝ) : Prop :=
  (∀ h ∈ H, 0 < h.2) ∧ ∀ x ∈ P, ∀ h ∈ H, L*h.2 < dist x h.1

private def Good (P : Finset X) (k : ℕ) (c A : ℝ) (H : Finset (X×ℝ)) (a : Ring X) : Prop :=
  0 ≤ a.inner ∧ k ≤ (ringPts P a).card ∧ ∀ h ∈ H, Disjoint (a.region c) (hole A h)

private theorem step [DecidableEq X] {c : ℝ} (B : Budget c) (P : Finset X) (H : Finset (X×ℝ))
    (hp : Safe P H B.L) (k : ℕ) (z : X) (hz : z ∈ P) (r : ℝ) (hr : 0 < r)
    (hk : k ≤ (ballPts P z r).card) :
    ∃ (H' : Finset (X×ℝ)) (pre : List (Ring X)),
        Safe (P \ ballPts P z (B.L*r)) H' B.L ∧
        (∀ h ∈ H, ∀ x ∈ hole B.A h, ∃ h' ∈ H', x ∈ hole B.A h') ∧
        (∀ a ∈ pre, Good P k c B.A H a ∧ a.region c ⊆ hole B.A (z,r)) ∧
        pre.Pairwise (fun a b => Disjoint (a.region c) (b.region c)) ∧
        (z,r) ∈ H' ∧ 1 + H'.card ≤ H.card + 2*pre.length := by
  classical
  obtain ⟨hc,hb,hbd,hd,hdA,hA,hAL,hL⟩ := B.props
  let near := H.filter fun h => dist z h.1 ≤ B.d*r
  let H' := insert (z,r) (H \ near)
  have hsub : near ⊆ H := filter_subset _ _
  have hm : (z,r) ∈ H' := by simp [H']
  have hcH : H'.card ≤ (H.card-near.card)+1 := by
    simpa [H',card_sdiff_of_subset hsub] using card_insert_le (z,r) (H \ near)
  have hnear : near.card ≤ H.card := card_le_card hsub
  have kept : Safe (P \ ballPts P z (B.L*r)) H' B.L := by
    constructor
    · intro h hh
      rcases mem_insert.mp hh with rfl|hh
      · exact hr
      · exact hp.1 h (mem_sdiff.mp hh).1
    · intro p hpm h hh
      obtain ⟨hpm,hout⟩ := mem_sdiff.mp hpm
      rcases mem_insert.mp hh with rfl|hh
      · exact lt_of_not_ge (fun h => hout (mem_filter.mpr ⟨hpm,h⟩))
      · exact hp.2 p hpm h (mem_sdiff.mp hh).1
  have oldrad (h) (hh : h ∈ H) : 2*B.A*h.2 < dist z h.1 :=
    (mul_le_mul_of_nonneg_right hAL (hp.1 h hh).le).trans_lt (hp.2 z hz h hh)
  have cover : ∀ h ∈ H, ∀ x ∈ hole B.A h, ∃ h' ∈ H', x ∈ hole B.A h' := by
    intro h hh x hx
    by_cases hn : h ∈ near
    · use (z,r), hm
      have hz' := (mem_filter.mp hn).2
      change dist x h.1 ≤ B.A*h.2 at hx
      change dist x z ≤ B.A*r
      have hv := dist_triangle x h.1 z
      rw [dist_comm h.1 z] at hv
      have ho := oldrad h hh
      have hdz := mul_le_mul_of_nonneg_right B.hA hr.le
      nlinarith
    · exact ⟨h,mem_insert_of_mem (mem_sdiff.mpr ⟨hh,hn⟩),hx⟩
  -- Any old protected region at a distant center misses a half-radius test.
  have away (h) (hh : h ∈ H) (x : X) (hx : 2*dist x z ≤ dist z h.1) : x ∉ hole B.A h := by
    intro hxh
    change dist x h.1 ≤ B.A*h.2 at hxh
    have := dist_triangle z x h.1
    rw [dist_comm z x] at this
    linarith [oldrad h hh]
  by_cases htwo : 2 ≤ near.card
  · exact ⟨H', [], kept, cover, by simp, by simp, hm, by simp; omega⟩
  have uniq (u) (hu : u ∈ near) (h) (hh : h ∈ near) : u=h := by
    by_contra he
    have hss : {u,h} ⊆ near := insert_subset hu (singleton_subset_iff.mpr hh)
    have := card_le_card hss
    simpa [he] using htwo (by simpa [he] using this)
  by_cases small : ∃ h ∈ H, dist z h.1 ≤ B.b*r
  · obtain ⟨u,hu,hzu⟩ := small
    let a : Ring X := ⟨u.1,B.L*u.2,(B.b+1)*r⟩
    have hn : u ∈ near := mem_filter.mpr ⟨hu,hzu.trans (mul_le_mul_of_nonneg_right hbd hr.le)⟩
    have a_in : ballPts P z r ⊆ ringPts P a := by
      intro x hx
      obtain ⟨hxp,hxz⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hxp,?_⟩
      change B.L*u.2 ≤ 1*dist x u.1 ∧ dist x u.1 ≤ 1*((B.b+1)*r)
      simp only [one_mul]
      constructor
      · exact (hp.2 x hxp u hu).le
      · linarith [dist_triangle x z u.1]
    have rs (x) (hx : x ∈ a.region c) : 2*dist x z ≤ B.d*r := by
      have huu := hx.2
      change dist x u.1 ≤ c*((B.b+1)*r) at huu
      have := dist_triangle x u.1 z
      rw [dist_comm u.1 z] at this
      linarith [mul_le_mul_of_nonneg_right B.hd hr.le]
    have protect : a.region c ⊆ hole B.A (z,r) := by
      intro x hx
      change dist x z ≤ B.A*r
      linarith [rs x hx,mul_le_mul_of_nonneg_right hdA hr.le,dist_nonneg (x:=x) (y:=z)]
    have gd : Good P k c B.A H a := by
      refine ⟨mul_nonneg (by linarith) (hp.1 u hu).le,hk.trans (card_le_card a_in), ?_⟩
      intro h hh
      apply Set.disjoint_left.mpr
      intro x hx hxh
      by_cases hhu : h ∈ near
      · obtain rfl := uniq u hn h hhu
        have hi := hx.1
        change B.L*u.2 ≤ c*dist x u.1 at hi
        change dist x u.1 ≤ B.A*u.2 at hxh
        have ht := mul_lt_mul_of_pos_right B.hL (hp.1 u hu)
        have hn := mul_le_mul_of_nonneg_left hxh hc
        have hz' : 0 ≤ B.A*c*u.2 := mul_nonneg (mul_nonneg hA.le hc) (hp.1 u hu).le
        linarith
      · have hv : B.d*r < dist z h.1 := lt_of_not_ge (fun hle => hhu <| mem_filter.mpr ⟨hh,hle⟩)
        exact away h hh x ((rs x hx).trans hv.le) hxh
    exact ⟨H',[a],kept,cover,by simpa using And.intro gd protect,by simp,hm,by simp; omega⟩
  · let a : Ring X := ⟨z,0,r⟩
    have a_in : ballPts P z r ⊆ ringPts P a := by
      intro x hx
      obtain ⟨hxp,hxz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxp,by simpa [a,Ring.region,dist_nonneg] using hxz⟩
    have protect : a.region c ⊆ hole B.A (z,r) := by
      intro x hx
      have hv := hx.2
      change dist x z ≤ c*r at hv
      change dist x z ≤ B.A*r
      exact hv.trans (mul_le_mul_of_nonneg_right (by linarith [B.hb]) hr.le)
    have gd : Good P k c B.A H a := by
      refine ⟨le_rfl,hk.trans (card_le_card a_in),?_⟩
      intro h hh
      apply Set.disjoint_left.mpr
      intro x hx hxh
      have hv : B.b*r < dist z h.1 := lt_of_not_ge (fun hle => small ⟨h,hh,hle⟩)
      have hw := hx.2
      change dist x z ≤ c*r at hw
      apply away h hh x _ hxh
      linarith [mul_le_mul_of_nonneg_right B.hb hr.le]
    exact ⟨H',[a],kept,cover,by simpa using And.intro gd protect,by simp,hm,by simp; omega⟩

/-- A smallest closed ball with `k` labels exists; every set with strictly smaller
pair-diameter has fewer than `k` labels. All centers may be taken among the labels. -/
theorem min_k_ball (P : Finset X) {k : ℕ} (hk : 2 ≤ k) (hs : k ≤ P.card) :
    ∃ z ∈ P, ∃ r : ℝ, 0 < r ∧ k ≤ (ballPts P z r).card ∧
      ∀ F : Finset X, F ⊆ P → (∀ x ∈ F, ∀ y ∈ F, dist x y < r) → F.card < k := by
  classical
  let candidates := (P ×ˢ P).filter fun i => k ≤ (ballPts P i.1 (dist i.2 i.1)).card
  have somez : candidates.Nonempty := by
    have hp : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := hp
    obtain ⟨y,hy,hbig⟩ := Finset.exists_max_image P (dist · z) ⟨z,hz⟩
    use (z,y)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,hs.trans (card_le_card ?_)⟩
    exact fun i hi => mem_filter.mpr ⟨hi,hbig i hi⟩
  obtain ⟨⟨z,y⟩,hzy,hmin⟩ := Finset.exists_min_image candidates (fun i => dist i.2 i.1) somez
  obtain ⟨hc,hgood⟩ := mem_filter.mp hzy
  obtain ⟨hz,hy⟩ := mem_product.mp hc
  change k ≤ (ballPts P z (dist y z)).card at hgood
  have hr : 0 < dist y z := by
    by_contra! hr
    have h : ballPts P z (dist y z) ⊆ {z} := by
      intro i hi
      exact mem_singleton.mpr (dist_le_zero.mp ((mem_filter.mp hi).2.trans hr))
    have hh := card_le_card h
    simp only [card_singleton] at hh
    omega
  refine ⟨z,hz,dist y z,hr,hgood,?_⟩
  intro F hFP hdiam
  by_contra! hbig
  have hF : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht⟩ := hF
  obtain ⟨v,hv,hfar⟩ := exists_max_image F (dist · t) ⟨t,ht⟩
  have hsub : F ⊆ ballPts P t (dist v t) := fun i hi => mem_filter.mpr ⟨hFP hi,hfar i hi⟩
  have hcan : (t,v) ∈ candidates := mem_filter.mpr
    ⟨mem_product.mpr ⟨hFP ht,hFP hv⟩,hbig.trans (card_le_card hsub)⟩
  exact (hdiam v hv t ht).not_ge (hmin (t,v) hcan)

private theorem grid_bound (L : ℝ) : ∃ Q : ℕ, ∀ (P : Finset ℂ) (z : ℂ) {r : ℝ} {k : ℕ},
    0 < r → (∀ F : Finset ℂ, F ⊆ P → (∀ x ∈ F, ∀ y ∈ F, dist x y < r) → F.card < k) →
      (ballPts P z (L*r)).card ≤ Q*k := by
  classical
  obtain ⟨M,hM⟩ := exists_int_ge (4*L)
  let I : Finset ℤ := Icc (-M) M
  use (I ×ˢ I).card
  intro P z r k hr hsmall
  let tag (x : ℂ) : ℤ × ℤ := (⌊4*(x.re-z.re)/r⌋,⌊4*(x.im-z.im)/r⌋)
  have hcoordinate (u : ℝ) (h : |u| ≤ L*r) : ⌊4*u/r⌋ ∈ I := by
    obtain ⟨hu,hv⟩ := abs_le.mp h
    have h0 (a : ℝ) (hal : a ≤ L*r) : 4*a/r ≤ (M:ℝ) := by
      rw [div_le_iff₀ hr]
      nlinarith [mul_le_mul_of_nonneg_right hM hr.le]
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      norm_num
      have ht := h0 (-u) (by linarith)
      simp only [mul_neg,neg_div] at ht
      linarith
    · simpa using Int.floor_le_floor (h0 u hv)
  have hmap : Set.MapsTo tag (↑(ballPts P z (L*r))) (↑(I ×ˢ I)) := by
    intro x hx
    have he : dist x z ≤ L*r := (mem_filter.mp hx).2
    rw [dist_eq_norm] at he
    exact mem_product.mpr ⟨hcoordinate _ ((Complex.abs_re_le_norm (x-z)).trans he),
      hcoordinate _ ((Complex.abs_im_le_norm (x-z)).trans he)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc _ ≤ ∑ _t ∈ I ×ˢ I, k := Finset.sum_le_sum (fun t _ => by
         apply Nat.le_of_lt (hsmall _ ((filter_subset _ _).trans (filter_subset _ _)) ?_)
         intro x hx y hy
         replace hx : tag x = t := (mem_filter.mp hx).2
         replace hy : tag y = t := (mem_filter.mp hy).2
         have ht := hx.trans hy.symm
         have close (u v w : ℝ) (hf : ⌊4*(u-w)/r⌋=⌊4*(v-w)/r⌋) : |u-v| < r/4 := by
           have h1 := Int.floor_le (4*(u-w)/r)
           have h2 := Int.lt_floor_add_one (4*(u-w)/r)
           have h3 := Int.floor_le (4*(v-w)/r)
           have h4 := Int.lt_floor_add_one (4*(v-w)/r)
           rw [hf] at h1 h2
           have h5 : (4*(u-w))/r - (4*(v-w))/r < 1 := by linarith
           have h6 : (4*(v-w))/r - (4*(u-w))/r < 1 := by linarith
           rw [←sub_div,div_lt_iff₀ hr] at h5 h6
           rw [abs_lt]
           constructor <;> linarith
         have ht1 := close x.re y.re z.re (congrArg Prod.fst ht)
         have ht2 := close x.im y.im z.im (congrArg Prod.snd ht)
         have hn := Complex.norm_le_abs_re_add_abs_im (x-y)
         simp only [Complex.sub_re,Complex.sub_im] at hn
         rw [dist_eq_norm]
         linarith)
       _ = _ := by simp

private theorem pack_aux [DecidableEq X] {c : ℝ} (B : Budget c) (k Q : ℕ)
    (choose : ∀ P : Finset X, k ≤ P.card → ∃ z ∈ P, ∃ r : ℝ, 0 < r ∧
      k ≤ (ballPts P z r).card ∧ (ballPts P z (B.L*r)).card ≤ Q) (P : Finset X) :
    ∀ H, Safe P H B.L → ∃ arr : List (Ring X),
      (∀ a ∈ arr, Good P k c B.A H a) ∧
      arr.Pairwise (fun a b => Disjoint (a.region c) (b.region c)) ∧
      P.card ≤ k + Q*(H.card + 2*arr.length) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro H hs
    by_cases large : k ≤ P.card
    · obtain ⟨z,hz,r,hr,hcount,hcheap⟩ := choose P large
      let removed := ballPts P z (B.L*r)
      let rem := P \ removed
      have hsub : rem ⊆ P := Finset.sdiff_subset
      have hpos : 1 ≤ B.L := B.props.2.2.2.2.2.2.2
      have hit : z ∈ removed := mem_filter.mpr ⟨hz,by simpa using mul_nonneg (by linarith : 0 ≤ B.L) hr.le⟩
      have small : rem ⊂ P := (Finset.ssubset_iff_of_subset hsub).mpr ⟨z,hz,by simp [rem,hit]⟩
      obtain ⟨H',pre,hs',cover,hpre,hpw,hcenter,hgain⟩ := step B P H hs k z hz r hr hcount
      obtain ⟨arr,ha,hpw',hcount'⟩ := ih rem small H' hs'
      refine ⟨pre++arr,?_,?_,?_⟩
      · intro a hmem
        rcases List.mem_append.mp hmem with h|h
        · exact (hpre a h).1
        · obtain ⟨hi,hk,hold⟩ := ha a h
          refine ⟨hi,hk.trans (card_le_card ?_),?_⟩
          · exact Finset.filter_subset_filter _ hsub
          · intro j hj
            apply Set.disjoint_left.mpr
            intro x hx hxj
            obtain ⟨u,hu,hxu⟩ := cover j hj x hxj
            exact Set.disjoint_left.mp (hold u hu) hx hxu
      · apply List.pairwise_append.mpr
        refine ⟨hpw,hpw',?_⟩
        intro a hap b hba
        exact Disjoint.mono_left (hpre a hap).2 ((ha b hba).2.2 (z,r) hcenter).symm
      · rw [List.length_append]
        have hforce : 1 + (H'.card + 2*arr.length) ≤ H.card + 2*(pre.length+arr.length) := by omega
        have hm := Nat.mul_le_mul_left Q hforce
        have hcost : P.card ≤ rem.card + Q := by
          have hsubr : removed ⊆ P := filter_subset _ _
          have hn : rem.card = P.card - removed.card := card_sdiff_of_subset hsubr
          change removed.card ≤ Q at hcheap
          omega
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
    · exact ⟨[],by simp,by simp,by simp;omega⟩

/-- For all finite distinct complex labels and each integer load `k≥2`, select
`Ω_c(|P|/k)` annuli each containing at least `k` labels. Even after dilating
both boundaries by a prescribed constant `c≥1` they are pairwise disjoint. -/
theorem complex_annulus_packing {c : ℝ} (hc : 1 ≤ c) : ∃ Q : ℕ,
    ∀ (P : Finset ℂ) {k : ℕ}, 2 ≤ k → ∃ arr : List (Ring ℂ),
      (∀ a ∈ arr, 0 ≤ a.inner ∧ k ≤ (ringPts P a).card) ∧
      arr.Pairwise (fun a b => Disjoint (a.region c) (b.region c)) ∧
      P.card ≤ k + Q*k*arr.length := by
  classical
  let B := budget c hc
  obtain ⟨Q,hQ⟩ := grid_bound B.L
  refine ⟨2*Q,?_⟩
  intro P k hk
  have choose : ∀ W : Finset ℂ, k ≤ W.card → ∃ z ∈ W, ∃ r : ℝ, 0 < r ∧
      k ≤ (ballPts W z r).card ∧ (ballPts W z (B.L*r)).card ≤ Q*k := by
    intro W hbig
    obtain ⟨z,hz,r,hr,hh,ha⟩ := min_k_ball W hk hbig
    exact ⟨z,hz,r,hr,hh,hQ W z hr ha⟩
  obtain ⟨arr,ha,hp,hm⟩ := pack_aux B k (Q*k) choose P ∅ (by simp [Safe])
  refine ⟨arr,fun a ha' => ⟨(ha a ha').1,(ha a ha').2.1⟩,hp,?_⟩
  simpa [mul_comm,mul_left_comm,mul_assoc] using hm


noncomputable def load {I : Type*} (U : Finset I) (p : I → X) (a : Ring X) (c : ℝ) : ℕ := by
  classical exact (U.filter fun i => p i ∈ a.region c).card

private theorem lists_budget {I : Type*} (p : I → X) (arr : List (Ring X)) (c : ℝ) (T : ℕ)
    (U : Finset I) (hp : arr.Pairwise (fun a b => Disjoint (a.region c) (b.region c)))
    (h : ∀ a ∈ arr, T ≤ load U p a c) : arr.length*T ≤ U.card := by
  classical
  induction arr generalizing U with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hp
    let V := U.filter fun i => p i ∈ a.region c
    have H := ih (U \ V) ht (by
      intro b hb
      have he : ((U \ V).filter fun i => p i ∈ b.region c) = U.filter fun i => p i ∈ b.region c := by
        ext i
        simp [V,and_assoc]
        aesop (add safe forward (Set.disjoint_left.mp (hd _ hb)))
      simpa only [load,he] using (h b (List.mem_cons_of_mem _ hb)))
    have hn := h a (List.mem_cons_self ..)
    change T ≤ V.card at hn
    have hv : V ⊆ U := filter_subset _ _
    rw [card_sdiff_of_subset hv] at H
    have hVcard := card_le_card hv
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- A single heavy annulus has low dilated conflict load, for any finite multiset
of conflict locations (represented by a finite index set `U`). Its constant is
independent of both point sets and their coordinate spacings. -/
theorem complex_good_annulus {c : ℝ} (hc : 1 ≤ c) : ∃ D : ℕ,
    ∀ {I : Type*} (U : Finset I) (p : I → ℂ) (P : Finset ℂ) {k : ℕ},
      2 ≤ k → 2*k ≤ P.card → ∃ a : Ring ℂ,
        0 ≤ a.inner ∧ k ≤ (ringPts P a).card ∧ P.card * load U p a c ≤ D*k*U.card := by
  classical
  obtain ⟨Q,hQ⟩ := complex_annulus_packing hc
  refine ⟨2*Q,?_⟩
  intro I U p P k hk hn
  obtain ⟨arr,ha,hdis,hsize⟩ := hQ P hk
  have hne : arr.toFinset.Nonempty := by
    by_contra! he
    simp at he
    subst arr
    simp at hsize
    omega
  obtain ⟨a,ham,hmin⟩ := exists_min_image arr.toFinset (fun a => load U p a c) hne
  have ha' := ha a (List.mem_toFinset.mp ham)
  have hle := lists_budget p arr c (load U p a c) U hdis (fun b hb => hmin b (List.mem_toFinset.mpr hb))
  refine ⟨a,ha'.1,ha'.2,?_⟩
  have hN : P.card ≤ 2*(Q*k*arr.length) := by omega
  calc P.card * load U p a c ≤ (2*(Q*k*arr.length))* load U p a c := Nat.mul_le_mul_right _ hN
       _ = 2*Q*k * (arr.length * load U p a c) := by ring
       _ ≤ 2*Q*k*U.card := Nat.mul_le_mul_left _ hle

end Erdos101.AnnPack25

#print axioms Erdos101.AnnPack25.complex_annulus_packing
#print axioms Erdos101.AnnPack25.complex_good_annulus
