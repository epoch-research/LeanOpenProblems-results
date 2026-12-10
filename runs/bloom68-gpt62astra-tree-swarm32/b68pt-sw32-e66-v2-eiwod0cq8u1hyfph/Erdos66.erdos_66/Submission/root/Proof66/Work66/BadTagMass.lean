import Submission.Proof66.Work66.Local

/-! Tags containing any nonregular representation after accounting for four operand carries. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.BadMass
open Finset

def partner (J n u : ℕ) := (n%J+J-u)%J

def badAt (L : Layout) (i j n J s : ℕ) (cx cy : Fin 2) : Finset (Fin J) := by
  classical
  let l := L.slot s
  exact univ.filter fun u : Fin J => ¬ l.regular (u.val%L.J i) (partner J n u.val % L.J j)
    (Slot.shift l.p cx.val (l.x (L.dig s n))) (Slot.shift l.p cy.val (l.y (L.dig s n)))

def badTags (L : Layout) (i j n J : ℕ) : Finset (Fin J) :=
  (L.active i ∩ L.active j).biUnion fun s => univ.biUnion fun cx : Fin 2 =>
    univ.biUnion fun cy : Fin 2 => badAt L i j n J s cx cy

lemma partner_add {J a b n : ℕ} (hJ:0 < J) (hn:a+b=n) : partner J n (a%J) = b%J := by
  unfold partner
  have ha : a%J ≡ a [MOD J] := by simp [Nat.ModEq]
  apply ha.add_left_cancel
  rw [show a%J + (n%J+J-a%J) = n%J+J by have:=Nat.mod_lt a hJ; omega, hn]
  simp [Nat.ModEq]

lemma summed_field_shift {a b n : ℕ} (hn:a+b=n) (Q p : ℕ) (hp:0 < p) :
    ∃ c : Fin 2, (a/Q%p + b/Q%p)%p = Slot.shift p c.val (n/Q%p) := by
  have hl := Nat.div_add_div_le_add_div (x:=a) (y:=b) (z:=Q)
  have hu := Nat.add_div_le_div_add_div_add_one a b Q
  rw [hn] at hl hu
  let c := n/Q-(a/Q+b/Q)
  have hs : a/Q+b/Q+c=n/Q := by dsimp [c]; exact Nat.add_sub_of_le hl
  have hc : c < 2 := by dsimp [c]; omega
  refine ⟨⟨c,hc⟩,?_⟩
  rw [←Nat.add_mod]
  change a/Q+b/Q ≡ n/Q%p+p-c [MOD p]
  apply Nat.ModEq.add_right_cancel' c
  rw [hs,Nat.sub_add_cancel (by omega)]
  simp [Nat.ModEq]

private lemma dx (L : Layout) (s a : ℕ) : (L.slot s).x (L.dig s a) = a/L.M s % (L.slot s).p := by
  unfold Slot.x Layout.dig
  apply Nat.mod_mod_of_dvd
  unfold Slot.size; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
private lemma dy (L : Layout) (s a : ℕ) : (L.slot s).y (L.dig s a) = a/(L.M s*(L.slot s).p*(L.slot s).S)%(L.slot s).p := by
  unfold Slot.y Layout.dig Slot.size
  have h (x p S : ℕ) : x%(p*S*p*S)/p/S%p = x/p/S%p := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
    simp [Nat.mul_assoc,Nat.mod_mul_right_div_self, Nat.mul_mod_mul_right]
  rw [h,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, Nat.mul_assoc]

lemma actual_bad_mem (L : Layout) {i j n J a b : ℕ} (hn : a+b=n)
    (hJ : 0 < J) (hi:L.J i ∣ J) (hj : L.J j ∣ J) (bad : ¬L.regularPair i j a b) :
    (⟨a%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ badTags L i j n J := by
  classical
  unfold Layout.regularPair at bad; push Not at bad
  obtain ⟨s,hs,he⟩:=bad
  have hp:= Nat.zero_lt_one.trans (L.slot s).hp
  obtain ⟨cx,ex⟩:=summed_field_shift hn (L.M s) (L.slot s).p hp
  obtain ⟨cy,ey⟩:=summed_field_shift hn (L.M s*(L.slot s).p*(L.slot s).S) (L.slot s).p hp
  refine mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨cx,mem_univ _,mem_biUnion.mpr ⟨cy,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩⟩
  simp only [partner_add hJ hn,Nat.mod_mod_of_dvd a hi,Nat.mod_mod_of_dvd b hj,
    dx,dy,←ex,←ey,Layout.tag] at he ⊢
  exact he

lemma card_badTags_le (L : Layout) (i j n J : ℕ) (B : ℕ → ℕ)
    (hB : ∀ s ∈ L.active i ∩ L.active j, ∀ cx cy, (badAt L i j n J s cx cy).card ≤ B s) :
    (badTags L i j n J).card ≤ 4 * ∑ s ∈ L.active i ∩ L.active j, B s := by
  calc _ ≤ ∑ s ∈ L.active i ∩ L.active j, (univ.biUnion (fun cx : Fin 2 =>
        univ.biUnion (fun cy : Fin 2 => badAt L i j n J s cx cy))).card := Finset.card_biUnion_le
       _ ≤ ∑ s ∈ L.active i ∩ L.active j, ∑ cx : Fin 2, ∑ cy : Fin 2, B s := by
         apply Finset.sum_le_sum; intro s hs
         refine Finset.card_biUnion_le.trans (sum_le_sum (fun cx _ => ?_))
         exact Finset.card_biUnion_le.trans (sum_le_sum (fun cy _ => hB s hs cx cy))
       _ = _ := by simp [Finset.mul_sum]; ring_nf
end E66.BadMass
