import Submission.Spacing

/-! # Counting large-square hits in geometric ranges about T³ -/

namespace Erdos208.Spacing
open Finset
set_option maxHeartbeats 1000000

private lemma close_impossible {a w R T : ℕ} (ha : 0 < a) (ht : 0 < T)
    (side : R^6*a ≤ T^3 ∨ R^3*T^3 ≤ a)
    (h3 : a^4 ≤ 26*T^9*w^3) (h4 : a^5 ≤ 68*T^9*w^6) (hw : 10*T^2*w ≤ R*a) : False := by
  rcases side with h|h
  · have h' : 1000000 * (T^12*a^5) ≤ 68 * (T^12*a^5) := calc
      _ = (10*T^2)^6 * a^5 := by ring
      _ ≤ (10*T^2)^6 * (68*T^9*w^6) := by gcongr
      _ = 68*T^9*(10*T^2*w)^6 := by ring
      _ ≤ 68*T^9*(R*a)^6 := by gcongr
      _ = 68*T^9*a^5*(R^6*a) := by ring
      _ ≤ 68*T^9*a^5*T^3 := by gcongr
      _ = _ := by ring
    have : 0 < T^12*a^5 := by positivity
    omega
  · have h' : 1000 * (T^6*a^4) ≤ 26 * (T^6*a^4) := calc
      _ = (10*T^2)^3 * a^4 := by ring
      _ ≤ (10*T^2)^3 * (26*T^9*w^3) := by gcongr
      _ = 26*T^9*(10*T^2*w)^3 := by ring
      _ ≤ 26*T^9*(R*a)^3 := by gcongr
      _ = 26*T^6*a^3*(R^3*T^3) := by ring
      _ ≤ 26*T^6*a^3*a := by gcongr
      _ = _ := by ring
    have : 0 < T^6*a^4 := by positivity
    omega

def Hit (X H p : ℕ) : Prop := 4000*H < p ∧ ∃ m : ℕ,
    128*H < m ∧ X < p*p*m ∧ p*p*m ≤ X+H

private lemma four_mem {S : Finset ℕ} (hs : 4 ≤ #S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b < c ∧ c < d := by
  let f := S.orderEmbOfFin rfl
  refine ⟨f ⟨0,by omega⟩, orderEmbOfFin_mem _ _ _, f ⟨1,by omega⟩, orderEmbOfFin_mem _ _ _,
    f ⟨2,by omega⟩, orderEmbOfFin_mem _ _ _, f ⟨3,by omega⟩, orderEmbOfFin_mem _ _ _,
    f.strictMono ?_, f.strictMono ?_, f.strictMono ?_⟩ <;> exact Nat.lt_succ_self _

private lemma band {X H R T : ℕ} (S : Finset ℕ) (hh : 0 < H) (ht : 0 < T) (hr : 0 < R)
    (hr' : R ≤ 2*T^2) (hx : X ≤ 2*T^9) (hits : ∀ p ∈ S, Hit X H p)
    (side : ∀ p ∈ S, R^6*p ≤ T^3 ∨ R^3*T^3 ≤ p)
    (span : ∀ a ∈ S, ∀ d ∈ S, d ≤ 64*a) :
    #S * R ≤ 3000*T^2 := by
  by_contra! hbad
  have hn : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right (by omega : 0 < #S * R))
  let p := S.min' hn
  have pm : p ∈ S := S.min'_mem hn
  have p0 : 0 < p := by have := (hits p pm).1; omega
  let f (q : ℕ) := (10*T^2*q)/(R*p)
  have hf : ∀ q ∈ S, f q ∈ range (640*T^2/R + 1) := by
    intro q hq
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
    apply le_of_mul_le_mul_right _ p0
    calc
      _ = 10*T^2*q/(R*p)*(R*p) := by unfold f; ring
      _ ≤ 10*T^2*q := Nat.div_mul_le_self _ _
      _ ≤ 10*T^2*(64*p) := Nat.mul_le_mul_left _ (span p pm q hq)
      _ = _ := by ring
  have hb : #(range (640*T^2/R + 1))*4 ≤ #S := by
    rw [card_range]
    apply le_of_lt (lt_of_not_ge ?_)
    intro hg
    have h1 := Nat.mul_le_mul_right R hg
    have h2 := Nat.div_mul_le_self (640*T^2) R
    rw [show (640*T^2/R + 1)*4*R = 4*(640*T^2/R*R) + 4*R by ring] at h1
    omega
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ hb
  obtain ⟨a,ma,b,mb,c,mc,d,md,hab,hbc,hcd⟩ := four_mem hj
  obtain ⟨ma,fa⟩ := mem_filter.mp ma
  obtain ⟨md,fd⟩ := mem_filter.mp md
  have w : 10*T^2*(d-a) ≤ R*a := by
    have he : 10*T^2*d/(R*p) = 10*T^2*a/(R*p) := fd.trans fa.symm
    have h1 := Nat.div_add_mod' (10*T^2*d) (R*p)
    have h2 := Nat.div_mul_le_self (10*T^2*a) (R*p)
    have h3 := Nat.mod_lt (10*T^2*d) (by positivity : 0 < R*p)
    have h4 := Nat.mul_le_mul_left R (show p ≤ a from S.min'_le a ma)
    rw [he] at h1
    rw [Nat.mul_sub]
    omega
  have hd : d ≤ 2*a := by
    have h1 : (2*T^2)*(d-a) ≤ (2*T^2)*a := calc
      _ ≤ 10*T^2*(d-a) := by gcongr; omega
      _ ≤ R*a := w
      _ ≤ 2*T^2*a := by gcongr
    have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
    omega
  obtain ⟨ha,A,hA,ea⟩ := hits a ma
  obtain ⟨_,B,_,eb⟩ := hits b (mem_filter.mp mb).1
  obtain ⟨_,C,_,ec⟩ := hits c (mem_filter.mp mc).1
  obtain ⟨_,D,_,ed⟩ := hits d md
  obtain ⟨e3,e4⟩ := four hh ha hA hab hbc hcd hd ea eb ec ed
  apply close_impossible (by omega : 0 < a) ht (side a ma) _ _ w
  · exact e3.trans (by rw [show 26*T^9 = 13*(2*T^9) by ring]; gcongr)
  · exact e4.trans (by rw [show 68*T^9 = 34*(2*T^9) by ring]; gcongr)

private def window (low : Bool) (T R p : ℕ) : Prop :=
  if low then R^6*p ≤ T^3 else R^3*T^3 ≤ p

private lemma radius {X H T R p : ℕ} (hh : 0 < H) (ht : 0 < T) (hx' : X+H ≤ 3*T^9)
    (low : Bool) (hr : 0 < R) (g : Hit X H p) (hp : window low T R p) : R ≤ 2*T^2 := by
    obtain ⟨ap,m,hm,_,hy⟩ := g
    have p0 : 0 < p := by omega
    by_contra! hbad
    cases low
    · change R^3*T^3 ≤ p at hp
      have h1 : p ≤ p*p*m := (Nat.le_mul_of_pos_right _ p0).trans (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : 8*T^9 ≤ p := calc
        _ = (2*T^2)^3*T^3 := by ring
        _ ≤ R^3*T^3 := by gcongr
        _ ≤ _ := hp
      have : 0 < T^9 := by positivity
      omega
    · change R^6*p ≤ T^3 at hp
      have h2 : 2*T^3 ≤ T^3 := calc
        _ = 2*T^2*T := by ring
        _ ≤ R*R := by gcongr; exact (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans (by omega)
        _ = R^2 := by ring
        _ ≤ R^6 := Nat.pow_le_pow_right hr (by decide)
        _ ≤ R^6*p := Nat.le_mul_of_pos_right _ p0
        _ ≤ _ := hp
      have : 0 < T^3 := by positivity
      omega

private lemma countAux {X H T : ℕ} (hh : 0 < H) (ht : 0 < T) (hx : X ≤ 2*T^9)
    (hx' : X+H ≤ 3*T^9) (low : Bool) (N R : ℕ) (hr : 0 < R) (hN : 2*T^2 < N + R)
    (S : Finset ℕ) (hits : ∀ p ∈ S, Hit X H p) (hw : ∀ p ∈ S, window low T R p) :
    #S * R ≤ 6000*T^2 := by
  classical
  induction N generalizing R S with
  | zero =>
    by_cases hn : S.Nonempty
    · obtain ⟨p,mp⟩ := hn
      exact False.elim (by have := radius hh ht hx' low hr (hits p mp) (hw p mp); omega)
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp
  | succ N ih =>
    by_cases hn : S.Nonempty
    · let U := S.filter fun p => window low T (2*R) p
      let V := S \ U
      have sub : U ⊆ S := filter_subset _ _
      have sub' : V ⊆ S := sdiff_subset
      have hU := ih (2*R) (by omega) (by omega) U (fun p h => hits p (sub h))
        (fun _ h => (mem_filter.mp h).2)
      have hv (p : ℕ) (mp : p ∈ V) : window low T R p ∧ ¬ window low T (2*R) p := by
        refine ⟨hw p (sub' mp), fun g => (mem_sdiff.mp mp).2 (mem_filter.mpr ⟨sub' mp,g⟩)⟩
      have hs : ∀ a ∈ V, ∀ d ∈ V, d ≤ 64*a := by
        intro a ma d md
        have ha := hv a ma
        have hd := hv d md
        cases low
        · change R^3*T^3 ≤ a ∧ ¬ (2*R)^3*T^3 ≤ a at ha
          change R^3*T^3 ≤ d ∧ ¬ (2*R)^3*T^3 ≤ d at hd
          rw [show (2*R)^3*T^3 = 8*(R^3*T^3) by ring] at hd
          omega
        · change R^6*a ≤ T^3 ∧ ¬ (2*R)^6*a ≤ T^3 at ha
          change R^6*d ≤ T^3 ∧ ¬ (2*R)^6*d ≤ T^3 at hd
          apply Nat.le_of_mul_le_mul_left _ (show 0 < R^6 by positivity)
          rw [show R^6*(64*a) = (2*R)^6*a by ring]
          omega
      obtain ⟨p,mp⟩ := hn
      have hV := band V hh ht hr (radius hh ht hx' low hr (hits p mp) (hw p mp)) hx (fun q h => hits q (sub' h))
        (fun q h => by have g := (hv q h).1; cases low; exact .inr g; exact .inl g) hs
      have hcard : #V + #U = #S := card_sdiff_add_card_eq_card sub
      rw [← hcard, add_mul]
      rw [show #U * (2*R) = 2*(#U*R) by ring] at hU
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp


/-- Split at `T³`, using the two estimates on opposite sides. -/
theorem count {X H T : ℕ} (hh : 0 < H) (ht : 0 < T) (hx : X ≤ 2*T^9)
    (hx' : X+H ≤ 3*T^9) (S : Finset ℕ) (hits : ∀ p ∈ S, Hit X H p) :
    #S ≤ 12000*T^2 := by
  let U := S.filter fun p => p ≤ T^3
  have hu : U ⊆ S := filter_subset _ _
  have h1 := countAux hh ht hx hx' true (2*T^2) 1 (by decide) (by omega) U
    (fun p h => hits p (hu h)) (fun p h => by
      change (1:ℕ)^6 * p ≤ T^3
      simpa only [one_pow,one_mul] using (show p ≤ T^3 from (mem_filter.mp h).2))
  have h2 := countAux hh ht hx hx' false (2*T^2) 1 (by decide) (by omega) (S \ U)
    (fun p h => hits p (mem_sdiff.mp h).1) (fun p h => by
      have : ¬ p ≤ T^3 := fun g => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,g⟩)
      change (1:ℕ)^3 * T^3 ≤ p
      simp only [one_pow,one_mul]; omega)
  have := card_sdiff_add_card_eq_card hu
  omega

/-- When `H` is much smaller than both factors, one base `p` contributes at most once. -/
theorem count_values {X H T : ℕ} (hh : 0 < H) (ht : 0 < T) (hx : X ≤ 2*T^9)
    (hx' : X+H ≤ 3*T^9) (S : Finset ℕ) (hs : S ⊆ Ioc X (X+H))
    (hr : ∀ y ∈ S, ∃ p m : ℕ, 4000*H < p ∧ 128*H < m ∧ y = p*p*m) :
    #S ≤ 12000*T^2 := by
  choose! p m g using hr
  have hinj : Set.InjOn p ↑S := by
    intro x mx y my he
    have hx1 := mem_Ioc.mp (hs mx)
    have hy1 := mem_Ioc.mp (hs my)
    obtain ⟨hp, _, ex⟩ := g x mx
    obtain ⟨_, _, ey⟩ := g y my
    have hp2 : H < p x*p x := lt_of_lt_of_le (by omega : H < p x)
      (Nat.le_mul_of_pos_right _ (by omega))
    rw [← he] at ey
    have eq : m x = m y := by
      rcases lt_trichotomy (m x) (m y) with hl|hl|hl
      · have hle := Nat.mul_le_mul_left (p x*p x) (show m x+1 ≤ m y from hl)
        rw [Nat.mul_add,Nat.mul_one] at hle
        omega
      · exact hl
      · have hle := Nat.mul_le_mul_left (p x*p x) (show m y+1 ≤ m x from hl)
        rw [Nat.mul_add,Nat.mul_one] at hle
        omega
    rw [ex,ey,eq]
  rw [← card_image_of_injOn hinj]
  apply count hh ht hx hx'
  intro q hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨hp,hm,ey⟩ := g y hy
  exact ⟨hp,m y,hm,by rw [← ey]; exact mem_Ioc.mp (hs hy)⟩

end Erdos208.Spacing
