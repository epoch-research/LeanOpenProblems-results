import FormalConjecturesUtil

/-! # A biased finite table is locally balanced on a small family of large sets. -/

set_option maxHeartbeats 2000000

namespace Erdos138.SparseLocal25
open Finset Fintype

private theorem two_terms (a n : ℕ) :
    a^(n+1)+(n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a^(n+1+1)+(n+1+1)*a^(n+1) ≤ (a^(n+1)+(n+1)*a^n)*(a+1) := by
        simp only [pow_succ]
        nlinarith only [Nat.zero_le ((n+1)*a^n)]
      _ ≤ ((a+1)^(n+1))*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ ..).symm

private theorem block (u : ℕ) (hu : 0 < u) : 2*(u-1)^u ≤ u^u := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp only [Nat.add_one_sub_one]
  calc
    2*a^(a+1) ≤ a^(a+1)+(a+1)*a^a := by rw [pow_succ]; ring_nf; omega
    _ ≤ _ := two_terms a a

private theorem decay (u b n : ℕ) (hu : 0 < u) (hb : u*b ≤ n) :
    2^b*(u-1)^n ≤ u^n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [pow_add, pow_add, pow_mul, pow_mul, ← Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (block u hu) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem weight_sum (s : Finset X) {H : ℕ} (hH : 0 < H) (v : Fin H) :
    (∑ b : X → Fin H, 2 ^ (s.card - (s.filter (fun x ↦ b x = v)).card)) =
      (2*H-1)^s.card * H^(Fintype.card X - s.card) := by
  classical
  let w (x : X) (y : Fin H) := if x ∈ s then (if y = v then 1 else 2) else 1
  have calc1 (b : X → Fin H) : ∏ x, w x (b x) = 2 ^ (s.card - (s.filter (fun x ↦ b x = v)).card) := by
    change (∏ x, if x ∈ s then _ else _) = _
    rw [← Finset.prod_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.prod_ite, Finset.filter_not]
    simp [Finset.card_sdiff_of_subset (Finset.filter_subset ..)]
  have calc2 (x : X) : ∑ y, w x y = if x ∈ s then 2*H-1 else H := by
    by_cases hx : x ∈ s
    · have he : (Finset.univ.filter (fun y : Fin H ↦ y = v)) = {v} := by ext; simp
      simp only [w, hx, if_true, Finset.sum_ite, Finset.sum_const]
      rw [Finset.filter_not, he]
      simp [Finset.card_univ_sdiff]
      omega
    · simp [w, hx]
  simp_rw [← calc1, ← Fintype.prod_sum, calc2]
  rw [Finset.prod_ite, Finset.filter_not]
  simp [Finset.card_univ_sdiff]

private theorem few_bad {H L : ℕ} (hH : 0 < H) (v : Fin H) (s : Finset X)
    (hsize : 4*H*L ≤ s.card) :
    (Finset.univ.filter fun b : X → Fin H ↦
      (s.filter (fun x ↦ b x = v)).card < s.card / (4*H)).card * 2^L ≤ H^(Fintype.card X) := by
  classical
  let n := s.card
  let u := n / (4*H)
  let bad := Finset.univ.filter fun b : X → Fin H ↦ (s.filter (fun x ↦ b x = v)).card < u
  change bad.card * 2^L ≤ _
  have h4H : 0 < 4*H := by positivity
  have hu : 4*H*u ≤ n := Nat.mul_div_le ..
  have hL : L ≤ u := (Nat.le_div_iff_mul_le h4H).2 (by simpa [mul_comm, n] using hsize)
  have hun : u ≤ n := Nat.div_le_self ..
  have hdec : 2^(L+u)*(2*H-1)^n ≤ (2*H)^n := decay _ _ _ (by positivity) (by nlinarith only [hu, Nat.mul_le_mul_left H hL])
  have hmass : bad.card * 2^(n-u) ≤ (2*H-1)^n * H^(Fintype.card X-n) := by
    calc
      _ = ∑ _b ∈ bad, (2:ℕ)^(n-u) := by simp
      _ ≤ ∑ b ∈ bad, (2:ℕ)^(n-(s.filter (fun x ↦ b x = v)).card) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbu := (Finset.mem_filter.mp hb).2
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hbu.le _)
      _ ≤ ∑ b : X → Fin H, (2:ℕ)^(n-(s.filter (fun x ↦ b x = v)).card) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ..) fun _ _ _ ↦ Nat.zero_le _
      _ = _ := by simpa only [n] using weight_sum s hH v
  have hN : n ≤ Fintype.card X := Finset.card_le_univ _
  apply Nat.le_of_mul_le_mul_right (c := 2^n) _ (by positivity)
  calc
    (bad.card*2^L)*2^n = 2^(L+u) * (bad.card * 2^(n-u)) := by
      rw [pow_add]
      conv_lhs => rw [← Nat.sub_add_cancel hun, pow_add]
      ac_rfl
    _ ≤ 2^(L+u)*((2*H-1)^n * H^(Fintype.card X-n)) := Nat.mul_le_mul_left _ hmass
    _ ≤ (2*H)^n * H^(Fintype.card X-n) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hdec
    _ = H^(Fintype.card X)*2^n := by rw [mul_pow, Nat.mul_assoc, ← pow_add, (by omega : n + (Fintype.card X - n) = Fintype.card X), Nat.mul_comm]

theorem exists_good {H L : ℕ} (hH : 2 ≤ H) (hL : 0 < L)
    (fam : Finset (Finset X)) (hcard : 4*fam.card ≤ 2^L)
    (hsize : ∀ s ∈ fam, 4*H*L ≤ s.card) :
    ∃ good : Finset (X → Fin H), H^(Fintype.card X) ≤ 2*good.card ∧
      ∀ b ∈ good, ∀ s ∈ fam, ∀ v : Fin H, v.val < 2 →
        s.card ≤ 8*H*(s.filter (fun x ↦ b x = v)).card := by
  classical
  let N := H^(Fintype.card X)
  let v (i : Fin 2) : Fin H := ⟨i.val, i.isLt.trans_le hH⟩
  let dom := fam ×ˢ (Finset.univ : Finset (Fin 2))
  let event (z : Finset X × Fin 2) := Finset.univ.filter (fun b : X → Fin H ↦
    (z.1.filter (fun x ↦ b x = v z.2)).card < z.1.card / (4*H))
  let bad := dom.biUnion event
  have hbad : bad.card ≤ dom.card * (N/2^L) := by
    apply Finset.card_biUnion_le_card_mul
    rintro ⟨s,i⟩ hs
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2^L)).2
      (few_bad (by omega) (v i) s (hsize s (Finset.mem_product.mp hs).1))
  have hdom : dom.card = fam.card * 2 := by simp [dom]
  have hbad' : 2*bad.card ≤ N := calc
    _ ≤ 2*(dom.card*(N/2^L)) := Nat.mul_le_mul_left _ hbad
    _ = (4*fam.card)*(N/2^L) := by rw [hdom]; ring
    _ ≤ 2^L * (N/2^L) := Nat.mul_le_mul_right _ hcard
    _ ≤ _ := Nat.mul_div_le ..
  refine ⟨badᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin]
    change N ≤ 2*(N-bad.card)
    omega
  · intro b hb s hs a ha
    let i : Fin 2 := ⟨a.val, ha⟩
    have hnot : b ∉ event (s,i) := fun hin ↦ (Finset.mem_compl.mp hb)
      (Finset.mem_biUnion.mpr ⟨(s,i), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, hin⟩)
    have hfreq : s.card / (4*H) ≤ (s.filter (fun x ↦ b x = a)).card := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h4 : 0 < 4*H := by positivity
    have hscale : 4*H ≤ s.card := by
      exact (Nat.le_mul_of_pos_right _ hL).trans (hsize s hs)
    have hfreq1 := ((Nat.one_le_div_iff h4).2 hscale).trans hfreq
    have hlt := (Nat.div_lt_iff_lt_mul h4).1 (Nat.lt_succ_of_le hfreq)
    exact hlt.le.trans (by nlinarith only [Nat.mul_le_mul_left H hfreq1])

end Erdos138.SparseLocal25
