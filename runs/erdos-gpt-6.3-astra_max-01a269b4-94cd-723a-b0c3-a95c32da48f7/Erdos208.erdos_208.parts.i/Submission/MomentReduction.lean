import Submission.Moments

/-! # Reduction of squarefree gaps to an integral moment problem on prime powers -/

namespace Erdos208
open Finset Filter Asymptotics

/-- A sufficient condition involving only finite sets of prime powers. The moments
are centered at the power indexed by `b`, in coordinates relative to that power.
There is no hypothesis about a short interval containing multiples. -/
def PrimePowerMoments : Prop :=
  ∀ k : ℕ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ S : Finset ℕ, L ≤ #S → ∀ p q : ℕ → ℕ,
    Set.InjOn p ↑S →
    (∀ i ∈ S, (p i).Prime ∧ L^2 < p i ∧ q i ≤ L^k ∧ ∃ e : ℕ, 2 ≤ e ∧ q i = p i ^ e) →
    ∃ b ∈ S, ∃ U : Finset ℕ, U ⊆ S ∧
      let u (i : ℕ) : ℝ := 1 - (q i : ℝ) / q b
      (∀ i ∈ U, |u i| * L ≤ 1) ∧
      ∃ c : ℕ → ℤ, (∑ i ∈ U, |(c i : ℝ)|) ≤ L ∧
      ∃ t : ℤ, ¬ (p b : ℤ) ∣ t ∧
        (∑ i ∈ U, (c i : ℝ)) = 0 ∧
        (∑ i ∈ U, (c i : ℝ) * u i) = (t : ℝ) / p b ∧
        ∀ j : ℕ, 2 ≤ j → j < k+2 → (∑ i ∈ U, (c i : ℝ) * u i ^ j) = 0

set_option maxHeartbeats 1500000

private lemma moment_block {k L X : ℕ} (hl : 262145 ≤ L) (hx : X ≤ L^k)
    (hg : ∀ y ∈ Ioc X (X + 262144 * L^2), ¬ Squarefree y) :
    ∃ S : Finset ℕ, L ≤ #S ∧ (∀ i ∈ S, i ≤ L^(k+3)) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≤ j + 16*L) ∧
      ∀ i ∈ S, ∃ p m : ℕ, p.Prime ∧ 16384 * L^2 < p ∧ 0 < m ∧ i = p*p*m := by
  let A := hits X (262144*L^2)
  let f (y : ℕ) := (y - (X+1))/(16*L)
  have hm : 16384*L * (16*L) = 262144*L^2 := by ring
  have hf : ∀ y ∈ A, f y ∈ range (16384*L) := by
    intro y hy
    obtain ⟨h1,h2,_⟩ := mem_hits.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 16*L)).mpr (by omega))
  have hb : #(range (16384*L))*L ≤ #A := by
    have h : 3 * (262144*L^2) ≤ 16 * #A := le_hits hg
    rw [card_range,show 16384*L*L = 16384*L^2 by ring]; omega
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    ⟨0, mem_range.mpr (by omega)⟩ hb
  have hL (y : ℕ) (hy : f y = j) : j*(16*L) + (y-(X+1))%(16*L) = y-(X+1) := by
    rw [← hy]; exact Nat.div_add_mod' _ _
  refine ⟨A.filter fun y => f y = j, hj, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := (mem_hits.mp (mem_filter.mp hi).1).2.1
    calc
      i ≤ L^k + 262144*L^2 := h1.trans (Nat.add_le_add_right hx _)
      _ ≤ L^(k+2) + 262144*L^(k+2) := by gcongr <;> omega
      _ = L^(k+2)*262145 := by ring
      _ ≤ L^(k+2)*L := by gcongr
      _ = _ := (pow_succ _ _).symm
  · intro i hi j' hj'
    obtain ⟨h,he⟩ := mem_filter.mp hi
    obtain ⟨h',he'⟩ := mem_filter.mp hj'
    have h1 := hL i he
    have h2 := hL j' he'
    have h3 := Nat.mod_lt (i-(X+1)) (by omega : 0 < 16*L)
    have h4 := (mem_hits.mp h).1
    have h5 := (mem_hits.mp h').1
    omega
  · intro i hi
    obtain ⟨hi1,_,p,hp,hpi,m,em⟩ := mem_hits.mp (mem_filter.mp hi).1
    have hm : 0 < m := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,mul_zero] at em; omega
    exact ⟨p,m,hp,by omega,hm,em⟩

/-- A bad interval forces failure of the moment condition at the indicated scale. -/
theorem intervals_of_moments (g : PrimePowerMoments) (k : ℕ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ X ≤ L^k, ∃ y ∈ Ioc X (X+262144*L^2), Squarefree y := by
  obtain ⟨N,hN⟩ := g (k+3)
  refine ⟨N+262145,?_⟩
  intro L hl X hx
  by_contra! hg
  obtain ⟨S,hs,hh,hclose,h⟩ := moment_block (by omega) hx hg
  have hL : L ≤ L^2 := Nat.le_self_pow (by decide) _
  choose! p a ha using h
  have hinj : Set.InjOn p ↑S := by
    intro i hi j hj he
    obtain ⟨_,hp,_,ei⟩ := ha i hi
    have ej := (ha j hj).2.2.2
    rw [← he] at ej
    have h1 := hclose i hi j hj
    have h2 := hclose j hj i hi
    have h3 : p i ≤ p i*p i := Nat.le_mul_of_pos_right _ (by omega)
    rcases lt_trichotomy (a i) (a j) with hlt|eq|hlt
    · have h4 := Nat.mul_le_mul_left (p i*p i) (show a i+1 ≤ a j from hlt)
      rw [Nat.mul_add,Nat.mul_one] at h4; omega
    · rw [ei,ej,eq]
    · have h4 := Nat.mul_le_mul_left (p i*p i) (show a j+1 ≤ a i from hlt)
      rw [Nat.mul_add,Nat.mul_one] at h4; omega
  have hw (i : ℕ) (hi : i ∈ S) : ∃ q m : ℕ,
      (∃ e : ℕ, 2 ≤ e ∧ q = p i ^ e) ∧ p i ≤ q ∧ ¬ p i ∣ m ∧ i = q*m ∧ 0 < m := by
    obtain ⟨hp,_,hp0,ei⟩ := ha i hi
    obtain ⟨j,m,hn,ej⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp0.ne' (p i) hp.ne_one
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => hn (by rw [h0]; exact dvd_zero _))
    refine ⟨p i ^ (2+j),m,⟨2+j,by omega,rfl⟩,Nat.le_self_pow (by omega) _,hn,?_,hm⟩
    exact ei.trans (by rw [ej,pow_add,sq]; ring)
  choose! q m hq using hw
  have hps (i : ℕ) (hi : i ∈ S) : (p i).Prime ∧ L^2 < p i ∧ q i ≤ L^(k+3) ∧
      ∃ e : ℕ, 2 ≤ e ∧ q i = p i ^ e := by
    obtain ⟨hp,hi',_,_⟩ := ha i hi
    obtain ⟨eq,_,_,ei,hm⟩ := hq i hi
    exact ⟨hp,by omega,(Nat.le_mul_of_pos_right (q i) hm).trans (ei ▸ hh i hi),eq⟩
  obtain ⟨b,hb,U,hU,hu,c,hc,t,ht,h0,h1,hj⟩ := hN L (by omega) S hs p q hinj hps
  obtain ⟨hp,hp',_,_⟩ := ha b hb
  obtain ⟨_,hbq,hcop,eb,_⟩ := hq b hb
  apply ht
  apply moment_obstruction U q m b (p b) hp hcop (by omega)
    (fun i => 1-(q i:ℝ)/q b) (fun _ _ => rfl) L (by exact_mod_cast (by omega : 2 ≤ L))
    (k+3+2) (by omega) hu _ _ c hc t h0 h1 hj
  · intro i hi
    have hi' := hU hi
    have h2 := hclose i hi' b hb
    have h3 : i ≤ 2 * L^(k+3) := by have := hh i hi'; omega
    have h4 : p b * m i ≤ 2 * L^(k+3) := by
      by_cases hu' : p b ≤ q i
      · exact (Nat.mul_le_mul_right _ hu').trans (by rw [← (hq i hi').2.2.2.1]; exact h3)
      · have h5 := hu i hi
        have il : (2:ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
        have q0 : (0:ℝ) < q b := by exact_mod_cast (by omega : 0 < q b)
        have h6 : (1 - (q i:ℝ)/q b) ≤ 1/2 := by
          have h7 : |1-(q i:ℝ)/q b| * (2:ℝ) ≤ 1 :=
            (mul_le_mul_of_nonneg_left il (abs_nonneg _)).trans h5
          linarith [le_abs_self (1-(q i:ℝ)/q b)]
        have h7 : (1:ℝ)/2 ≤ (q i:ℝ)/q b := by linarith
        have h8 : (q b:ℝ) ≤ 2 * q i := by linarith [(le_div_iff₀ q0).mp h7]
        have h9 : q b ≤ 2*q i := by exact_mod_cast h8
        calc
          p b*m i ≤ 2*q i*m i := by gcongr; omega
          _ = 2*i := by rw [mul_assoc, ← (hq i hi').2.2.2.1]
          _ ≤ _ := Nat.mul_le_mul_left _ (hh i hi')
    have h10 : 4 * L * p b * m i ≤ L^(k+3+2) := calc
      _ = 4 * L * (p b * m i) := by ring
      _ ≤ 4 * L * (2 * L^(k+3)) := by gcongr
      _ = L^(k+3)*(8*L) := by ring
      _ ≤ L^(k+3)*(L*L) := by gcongr; omega
      _ = _ := by ring
    exact_mod_cast h10
  · intro i hi
    have hi' := hU hi
    have ei := (hq i hi').2.2.2.1
    have hh1 : (i:ℝ) ≤ b + 16*(L:ℝ) := by exact_mod_cast hclose i hi' b hb
    have hh2 : (b:ℝ) ≤ i + 16*(L:ℝ) := by exact_mod_cast hclose b hb i hi'
    have h3 : |(q i:ℝ)*m i - (q b:ℝ)*m b| ≤ 16*(L:ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← ei, ← eb, abs_le]; constructor <;> linarith
    have h4 : p b * p b ≤ q b := by
      obtain ⟨e,he,eq⟩ := (hq b hb).1
      rw [eq, ← sq]; exact Nat.pow_le_pow_right (by omega) he
    calc
      _ ≤ 16 * (L:ℝ) * p b * (16*L) := by gcongr
      _ = (256 * (L:ℝ)^2) * p b := by ring
      _ ≤ _ := by exact_mod_cast (Nat.mul_le_mul_right (p b) (by omega : 256*L^2 ≤ p b)).trans h4

/-- The full asymptotic conclusion, conditional on the finite moment principle. -/
theorem gaps_of_moments (g : PrimePowerMoments) :
    ∀ ε > (0 : ℝ), (fun n => (Nat.nth Squarefree (n+1) - Nat.nth Squarefree n : ℝ))
      =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ)^ε) := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := intervals_of_moments g (2*k)
  refine gap_bound_of_intervals (k := k) (C := 1048576) (H₀ := (N+1)^2) he ?_ ?_
  · rw [mul_comm]; exact ((div_lt_iff₀ he).mp hk).le
  intro H hh X hx
  have h1 : H.sqrt^2 ≤ H := by rw [sq]; exact Nat.sqrt_le _
  have h2 := Nat.lt_succ_sqrt H
  have h3 : N+1 ≤ H.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using hh)
  have h4 : X ≤ (H.sqrt+1)^(2*k) := by
    rw [pow_mul]
    exact hx.trans (Nat.pow_le_pow_left (by simpa [sq] using h2.le) _)
  obtain ⟨y,hy,hsy⟩ := hN (H.sqrt+1) (by omega) X h4
  have h5 : (H.sqrt+1)^2 ≤ 4*H := calc
    _ ≤ (2*H.sqrt)^2 := by gcongr; omega
    _ = 4*H.sqrt^2 := by ring
    _ ≤ 4*H := Nat.mul_le_mul_left _ h1
  obtain ⟨h6,h7⟩ := mem_Ioc.mp hy
  exact ⟨y,mem_Ioc.mpr ⟨h6,by omega⟩,hsy⟩

end Erdos208
