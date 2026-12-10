import FormalConjecturesUtil

/-! A finite covering by pivots with large reduced sum. -/
namespace Erdos126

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
