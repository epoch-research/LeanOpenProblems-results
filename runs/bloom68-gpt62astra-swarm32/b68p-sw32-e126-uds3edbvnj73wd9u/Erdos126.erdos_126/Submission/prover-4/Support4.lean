import FormalConjecturesUtil

/-!
# Arithmetic and counting lemmas for restricted pairwise sums
-/

namespace Erdos126

/-- The primes occurring among pair sums (only unequal elements are used). -/
def sumPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a,b⟩ ∈ A.offDiag, (a + b)).primeFactors

lemma prime_mem_sumPrimes {A : Finset ℕ} {p : ℕ} (hp : p ∈ sumPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

lemma pairFactors_subset_sumPrimes {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) : (a + b).primeFactors ⊆ sumPrimes A := by
  have hd : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩
  have hprod : (∏ i ∈ A.offDiag, (i.1 + i.2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ⟨x,y⟩ hxy
    have h : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    dsimp
    omega
  exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun (i : ℕ × ℕ) ↦ i.1 + i.2) hd) hprod

/-- Discard zero, then divide out the common divisor without introducing any new prime. -/
lemma exists_primitive_for_sumPrimes (A : Finset ℕ) (hc : 2 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ sumPrimes A) := by
  classical
  let D := A.erase 0
  have hD : A.card - 1 ≤ D.card := Finset.pred_card_le_card_erase
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hn (a) (ha : a ∈ D) : a ≠ 0 := (Finset.mem_erase.mp ha).1
  obtain ⟨g, hmult, hgcd⟩ := Finset.extract_gcd (id : ℕ → ℕ) ⟨x, hx⟩
  have hπ : Set.InjOn g ↑D := by
    intro a ha b hb he
    calc a = D.gcd id * g a := hmult a ha
         _ = D.gcd id * g b := by rw [he]
         _ = b := (hmult b hb).symm
  refine ⟨D.image g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hπ]; omega
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    apply Nat.pos_of_ne_zero
    intro h
    exact hn b hb (by simpa [h] using hmult b hb)
  · simpa [Finset.gcd_image] using hgcd
  · intro a ha b hb hab
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    have hzw : z ≠ w := fun he ↦ hab (congrArg g he)
    refine (Nat.primeFactors_mono ?_ (show z + w ≠ 0 by have := hn z hz; omega)).trans
      (pairFactors_subset_sumPrimes (Finset.mem_of_mem_erase hz) (Finset.mem_of_mem_erase hw) hzw)
    refine ⟨D.gcd id, ?_⟩
    calc
      z + w = D.gcd id * g z + D.gcd id * g w := congrArg₂ (· + ·) (hmult z hz) (hmult w hw)
      _ = _ := by ring

/-- For a primitive set of positive integers with restricted prime factors of pair sums,
all but the pivots have a large reduced sum with one of at most `S.card + 1` pivots. -/
theorem pivot_cover
    (A S : Finset ℕ) (M : ℕ) (hMA : M ∈ A)
    (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, Nat.Prime p)
    (hnorm : ∀ p ∈ S, ∃ a ∈ A, ¬ p ∣ a)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    ∃ P ⊆ A, P.card ≤ S.card+1 ∧ ∀ b ∈ A, b ∉ P →
      ∃ a ∈ P, 2*M ≤ ((a+b)/(a.gcd b))^(S.card+2) := by
  classical
  have hq : ∀ p : ℕ, ∃ a ∈ A, p ∈ S → ¬p ∣ a := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨a, ha, h⟩ := hnorm p hp
      exact ⟨a,ha,fun _ => h⟩
    · exact ⟨M,hMA,fun h => (hp h).elim⟩
  choose q hqA hqD using hq
  let P := insert M (S.image q)
  have hMP : M ∈ P := Finset.mem_insert_self ..
  have hqP (p : ℕ) (hp : p ∈ S) : q p ∈ P :=
    Finset.mem_insert_of_mem <| Finset.mem_image_of_mem _ hp
  have hPA : P ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hMA
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      exact hqA _
  refine ⟨P,hPA,(Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1),?_⟩
  intro b hb hbP
  have hb0 := hpos b hb
  have hM0 := hpos M hMA
  have hbM : M ≠ b := by rintro rfl; exact hbP hMP
  let g := M.gcd b
  let F (a : ℕ) := (a+b)/(a.gcd b)
  obtain ⟨a, ha, hR⟩ := P.exists_max_image F ⟨M,hMP⟩
  refine ⟨a,ha,?_⟩
  change 2*M ≤ (F a)^(S.card+2)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hM0
  have hgm : g ∣ M := Nat.gcd_dvd_left ..
  have hgb : g ∣ b := Nat.gcd_dvd_right ..
  have hgS : g.primeFactors ⊆ S := (Nat.primeFactors_mono (dvd_add hgm hgb)
    (show M+b ≠ 0 by omega)).trans (hsmooth _ hMA _ hb hbM)
  have hgsz : g ≤ (F a)^S.card := by
    calc g = ∏ p ∈ g.primeFactors, p^(g.factorization p) :=
            Nat.prod_primeFactors_pow_factorization hg0.ne'
         _ ≤ ∏ _ ∈ g.primeFactors, F a := by
            apply Finset.prod_le_prod'
            intro p hp
            have hps := hgS hp
            let d := (q p).gcd b
            have hdq : d ∣ q p := Nat.gcd_dvd_left ..
            have hdb : d ∣ b := Nat.gcd_dvd_right ..
            have hd0 := Nat.gcd_pos_of_pos_left b (hpos _ (hqA p))
            have hdv : b/d * d = b := Nat.div_mul_cancel hdb
            have hcop : d.Coprime (p^(g.factorization p)) :=
              (hpr _ hps).coprime_pow_of_not_dvd (fun h => hqD _ hps (h.trans hdq))
            have hpd : p ^ g.factorization p ∣ b/d :=
              hcop.symm.dvd_of_dvd_mul_right (by rw [hdv]; exact (Nat.ordProj_dvd g p).trans hgb)
            calc _ ≤ b/d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hb0 hdb) hd0) hpd
                 _ ≤ (q p+b)/d := Nat.div_le_div_right (by omega)
                 _ ≤ F a := hR _ (hqP _ hps)
         _ = (F a)^g.primeFactors.card := Finset.prod_const _
         _ ≤ (F a)^S.card := by
            apply Nat.pow_le_pow_right
            · exact (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < a+b)
                  (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)))
                  (Nat.gcd_pos_of_pos_right _ hb0))
            · exact Finset.card_le_card hgS
  have hMF : M/g + b/g = F M := (Nat.add_div_of_dvd_right hgm).symm
  have hmgpos : 0 < M/g := Nat.div_pos (Nat.le_of_dvd hM0 hgm) hg0
  have hbgpos : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb0 hgb) hg0
  have hfm : M/g ≤ F a := le_trans (by omega) (hR M hMP)
  have hf2 : 2 ≤ F a := le_trans (by omega) (hR M hMP)
  calc 2*M = 2*(M/g)*g := by rw [Nat.mul_assoc, Nat.div_mul_cancel hgm]
       _ ≤ F a*F a*((F a)^S.card) := Nat.mul_le_mul (Nat.mul_le_mul hf2 hfm) hgsz
       _ = (F a)^(S.card+2) := by rw [pow_add, pow_two, mul_comm]

/-- `pivot_cover` in logarithmic coordinates. -/
theorem pivot_cover_log
    (A S : Finset ℕ) (M : ℕ) (hMA : M ∈ A)
    (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, Nat.Prime p)
    (hnorm : ∀ p ∈ S, ∃ a ∈ A, ¬ p ∣ a)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    ∃ P ⊆ A, P.card ≤ S.card+1 ∧ ∀ b ∈ A, b ∉ P →
      ∃ a ∈ P, Real.log (2*(M:ℝ)) ≤ (S.card+2:ℝ)*Real.log (↑((a+b)/(a.gcd b)):ℝ) := by
  obtain ⟨P,hPA,hP,hcover⟩ := pivot_cover A S M hMA hpos hpr hnorm hsmooth
  refine ⟨P,hPA,hP,?_⟩
  intro b hb hbP
  obtain ⟨a,ha,h⟩ := hcover b hb hbP
  have hcast : (2*(M:ℝ)) ≤ (↑((a+b)/(a.gcd b)):ℝ)^(S.card+2) := by exact_mod_cast h
  have hM : (M:ℝ) > 0 := by exact_mod_cast hpos M hMA
  exact ⟨a,ha,by simpa [Real.log_pow] using Real.log_le_log (by positivity) hcast⟩

end Erdos126
