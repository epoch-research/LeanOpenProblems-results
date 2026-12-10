import Submission.Proof.HeightCalibrateTable

/-! Owner-floor optimization. Neither the field, the exception set, nor a height
occurs in the quantifiers selecting this parent. -/
namespace HeightCalibrate.Slots
open Finset Audit104.PoleLayer
noncomputable section
open scoped Classical
variable {I E : Type*} (T : Slots I E)

def load (S : Finset E) (U : Finset I) (c : I) := (fib (T.inner S U) T.p c).card
def phi (S : Finset E) (U : Finset I) (s : ℕ) := ∑ c ∈ T.hubs, (T.load S U c - s)
def live (S : Finset E) (U : Finset I) (s : ℕ) := (T.inner S U).filter fun e => s < T.load S U (T.p e)

theorem live_fib (S : Finset E) (U : Finset I) (s : ℕ) (c : I) :
    fib (T.live S U s) T.p c = if s < T.load S U c then fib (T.inner S U) T.p c else ∅ := by
  ext e; by_cases h : T.p e = c <;> by_cases h' : s < T.load S U c <;> simp [fib,live,h,h']

theorem phi_le (S : Finset E) (U : Finset I) (s : ℕ) : T.phi S U s ≤ (T.live S U s).card := by
  rw [← sum_fib _ T.p T.hubs (fun e _ => T.p_mem e)]; apply sum_le_sum
  intro c _; rw [T.live_fib]; split <;> simp_all [load]

theorem phi_full (S : Finset E) (s : ℕ) : S.card ≤ T.phi S T.ends s + T.hubs.card*s := by
  have h : T.inner S T.ends = S := filter_eq_self.mpr fun e _ => ⟨T.q_end e,T.r_end e⟩
  have sum := sum_le_sum (s := T.hubs) (f := fun c => T.load S T.ends c)
    (g := fun c => (T.load S T.ends c - s) + s) (fun _ _ => by omega)
  simpa [load,h,sum_fib _ T.p T.hubs (fun e _ => T.p_mem e),sum_add_distrib,phi] using sum

theorem phi_erase (S : Finset E) (W : Finset I) (s : ℕ) (v : I) : T.phi S W s ≤
    T.phi S (W.erase v) s + (T.star (T.live S W s) v).card := by
  rw [← sum_fib _ T.p T.hubs (fun e _ => T.p_mem e)]; unfold phi; rw [← sum_add_distrib]
  apply sum_le_sum; intro c _; by_cases hc : s < T.load S W c
  · have h := cover₂ (S := fib (T.inner S W) T.p c) (A := fib (T.inner S (W.erase v)) T.p c)
      (B := fib (T.star (T.live S W s) v) T.p c) (by
        intro e he; simp only [fib,inner,live,star,mem_filter,mem_erase] at *; obtain ⟨hh,eq⟩ := he
        simp_all; tauto)
    change T.load S W c ≤ T.load S (W.erase v) c + _ at h; omega
  · omega

theorem phi_split (S : Finset E) (W K : Finset I) (s : ℕ) : T.phi S W s ≤
    T.phi S K s + T.phi S (W \ K) s + (T.cross (T.live S W s) K).card + T.hubs.card*s := by
  rw [← sum_fib _ T.p T.hubs (fun e _ => T.p_mem e), ← Nat.nsmul_eq_mul, ← sum_const]
  unfold phi; rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum; intro c _; by_cases hc : s < T.load S W c
  · let A := fib (T.inner S K) T.p c; let B := fib (T.inner S (W \ K)) T.p c
    have h := cover₂ (S := fib (T.inner S W) T.p c) (A := A ∪ B)
      (B := fib (T.cross (T.live S W s) K) T.p c) (by
        intro e he; simp only [A,B,fib,inner,live,cross,mem_filter,mem_sdiff,mem_union] at *
        obtain ⟨hh,eq⟩ := he; simp_all; tauto)
    have ab := card_union_le A B
    change T.load S W c ≤ _ at h
    change _ ≤ T.load S K c + T.load S (W \ K) c at ab; omega
  · omega

structure Parent (S : Finset E) (d t s : ℕ) where
  W : Finset I
  A : Finset E
  subW : W ⊆ T.ends
  sub : A ⊆ S
  internal : ∀ e ∈ A, T.q e ∈ W ∧ T.r e ∈ W
  mass : d*d ≤ 4*A.card
  degree : ∀ v ∈ W, d ≤ (T.star A v).card
  busy : ∀ c ∈ A.image T.p, s < (fib A T.p c).card
  cuts : ∀ K ⊆ W, 2*t ≤ K.card → 2*t ≤ (W \ K).card → d*t ≤ (T.cross A K).card + T.hubs.card*s

/-- A positive linear degree target `d` with the cost of a floor `s` per owner.
The mass estimate deliberately does not depend on either small cut parameter. -/
theorem chooseParent (S : Finset E) (d t s : ℕ) (ht : 0 < t) (hd : 4*t+2 ≤ d)
    (hn : 0 < T.pins.card) (dense : d*T.pins.card + T.hubs.card*s ≤ S.card) :
    Nonempty (T.Parent S d t s) := by
  let n := T.pins.card
  have cap : S.card ≤ T.ends.card*n := by
    rw [← card_product]; exact card_le_card_of_injOn T.edge (fun e _ => mem_product.mpr ⟨T.q_end e,(T.end_mem e).2⟩) T.qr_inj.injOn
  have de : d ≤ T.ends.card := Nat.le_of_mul_le_mul_right ((Nat.le_add_right ..).trans (dense.trans cap)) hn
  let L := T.ends.powerset.filter fun U => 2*t ≤ U.card
  have memL (U : Finset I) : U ∈ L ↔ U ⊆ T.ends ∧ 2*t ≤ U.card := by simp [L]
  have he := (memL T.ends).2 ⟨Subset.rfl,by omega⟩
  let score (U : Finset I) : ℚ := T.phi S U s / ((U.card : ℚ)-t)
  obtain ⟨W,hw,opt⟩ := L.exists_max_image score ⟨_,he⟩
  obtain ⟨sw,tw⟩ := (memL W).1 hw
  let ρ := score W
  have pos {U : Finset I} (h : 2*t ≤ U.card) : 0 < (U.card : ℚ) - t := by exact sub_pos.mpr (by exact_mod_cast (show t < U.card by omega))
  have optimal {U : Finset I} (hu : U ⊆ T.ends) (tu : 2*t ≤ U.card) :
      (T.phi S U s : ℚ) ≤ ρ * (U.card-t) := (div_le_iff₀ (pos tu)).mp (opt _ ((memL _).2 ⟨hu,tu⟩))
  have eqw : (T.phi S W s : ℚ) = ρ * (W.card-t) := (div_eq_iff (pos tw).ne').mp rfl
  have ec : T.ends.card ≤ T.pins.card := card_le_card (subset_union_right (s₁ := T.hubs))
  have dw : (d : ℚ) ≤ ρ := by
    apply le_trans _ (opt _ he); apply (le_div_iff₀ (pos ((memL _).1 he).2)).2
    have eq := T.phi_full S s
    have : d*T.ends.card ≤ T.phi S T.ends s := (Nat.mul_le_mul_left d ec).trans (by omega)
    have h' : (d : ℚ)*T.ends.card ≤ T.phi S T.ends s := by exact_mod_cast this
    nlinarith only [h',show (0:ℚ) ≤ (d:ℚ)*t by positivity]
  have bound : (d : ℚ)*(W.card-t) ≤ T.phi S W s := eqw ▸ mul_le_mul_of_nonneg_right dw (pos tw).le
  have tw' : 2*(t:ℚ) ≤ W.card := by exact_mod_cast tw
  have sq : T.phi S W s ≤ W.card*W.card := by
    apply (T.phi_le ..).trans; rw [← card_product]; apply card_le_card_of_injOn T.edge _ T.qr_inj.injOn
    intro e he; exact mem_product.mpr (mem_filter.mp (mem_filter.mp he).1).2
  have big : d ≤ 2*W.card := by
    have wpos : (0:ℚ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
    have sq' : (T.phi S W s : ℚ) ≤ W.card*(W.card:ℚ) := by exact_mod_cast sq
    exact_mod_cast (le_of_mul_le_mul_right (show (d:ℚ)*W.card ≤ (2*W.card)*W.card by
      nlinarith only [bound,sq',mul_le_mul_of_nonneg_left tw' (Nat.cast_nonneg d)]) wpos)
  refine ⟨⟨W,T.live S W s,sw,(filter_subset ..).trans (filter_subset ..),
    fun e h => (mem_filter.mp (mem_filter.mp h).1).2,?_,?_,?_,?_⟩⟩
  · have b : (d:ℚ) ≤ 2*W.card := by exact_mod_cast big
    have a : (T.phi S W s : ℚ) ≤ (T.live S W s).card := by exact_mod_cast T.phi_le S W s
    exact_mod_cast (show (d:ℚ)*d ≤ 4*(T.live S W s).card by
        nlinarith only [bound,a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg d),mul_le_mul_of_nonneg_left tw' (Nat.cast_nonneg d)])
  · intro v hv; have erase := card_erase_of_mem hv; have u := optimal ((erase_subset v W).trans sw) (show 2*t ≤ (W.erase v).card by omega)
    have er : ((W.erase v).card : ℚ) = W.card - 1 := by rw [erase,Nat.cast_sub (card_pos.mpr ⟨v,hv⟩),Nat.cast_one]
    rw [er] at u; have drop : (T.phi S W s : ℚ) ≤ T.phi S (W.erase v) s + ((T.star (T.live S W s) v).card : ℚ) := by exact_mod_cast T.phi_erase S W s v
    exact_mod_cast (show (d:ℚ) ≤ (T.star (T.live S W s) v).card by linarith only [dw,eqw,u,drop])
  · intro c hc; obtain ⟨e,he,rfl⟩ := mem_image.mp hc; have h := (mem_filter.mp he).2; rwa [T.live_fib,if_pos h]
  · intro K hk h1 h2; have a := optimal (hk.trans sw) h1; have b := optimal (sdiff_subset.trans sw) h2
    have eq : ((W \ K).card : ℚ) = W.card - K.card := by rw [card_sdiff_of_subset hk,Nat.cast_sub (card_le_card hk)]
    rw [eq] at b
    have h : (T.phi S W s : ℚ) ≤ T.phi S K s + (T.phi S (W \ K) s : ℚ) + (T.cross (T.live S W s) K).card + T.hubs.card*(s:ℚ) := by exact_mod_cast T.phi_split S W K s
    exact_mod_cast (show (d:ℚ)*t ≤ (T.cross (T.live S W s) K).card + T.hubs.card*(s:ℚ) by
      linarith only [h,a,b,eqw,mul_le_mul_of_nonneg_right dw (Nat.cast_nonneg t)])
end
end HeightCalibrate.Slots
