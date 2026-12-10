import FormalConjecturesUtil

/-!
# CRT assembly of high-discrepancy blocks

A cyclic block has only relations with large nonzero integer height. Gluing
such blocks with pairwise coprime periods, and lifting the heights of the new
blocks past the previous height range, yields distinct subset sums globally.
-/

open scoped BigOperators

namespace E1Counter

def HasBlocks : Prop := ∀ s Q : ℕ, 0 < s → 0 < Q →
  ∃ (m p : ℕ) (c : Fin m → ℕ), 0 < p ∧ (∀ i, c i < p) ∧ Nat.Coprime p Q ∧
    4 * p ≤ 3 * 2 ^ m ∧ ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ 1) → e ≠ 0 →
    (p : ℤ) ∣ (∑ i, e i * (c i : ℤ)) →
    (s : ℤ) * p ≤ |∑ i, e i * ((p : ℤ) + c i)|

def TernIndep {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ e : Fin n → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * (a i : ℤ)) = 0 → e = 0

private theorem abs_signed_sum_le {n : ℕ} (a : Fin n → ℕ) (e : Fin n → ℤ)
    (he : ∀ i, |e i| ≤ 1) : |∑ i, e i * (a i : ℤ)| ≤ ((∑ i, a i : ℕ) : ℤ) := by
  push_cast
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa [abs_mul, abs_of_nonneg (Int.natCast_nonneg (a i))] using
    (mul_le_mul_of_nonneg_right (he i) (Int.natCast_nonneg (a i)))

private theorem glue_independent {n m P p : ℕ} (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hP : 0 < P) (hp : 0 < p) (hc : Nat.Coprime p P) (hin : TernIndep a)
    (hheight : ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ 1) → e ≠ 0 →
      (p : ℤ) ∣ (∑ i, e i * (c i : ℤ)) →
      (((∑ i, a i : ℕ) : ℤ) + 1) * p ≤ |∑ i, e i * ((p : ℤ) + c i)|) :
    TernIndep (Fin.addCases (fun i => p * a i) (fun j => P * (p + c j))) := by
  intro e he hz
  let u : Fin n → ℤ := fun i => e (Fin.castAdd m i)
  let v : Fin m → ℤ := fun j => e (Fin.natAdd n j)
  let S : ℤ := ∑ i, u i * (a i : ℤ)
  let H : ℤ := ∑ j, v j * ((p : ℤ) + c j)
  let R : ℤ := ∑ j, v j * (c j : ℤ)
  have hu (i) : |u i| ≤ 1 := he _
  have hv (j) : |v j| ≤ 1 := he _
  have hsum : (p : ℤ) * S + (P : ℤ) * H = 0 := by
    rw [Fin.sum_univ_add] at hz
    simp only [Fin.addCases_left, Fin.addCases_right, Nat.cast_mul, Nat.cast_add] at hz
    simpa only [u,v,S,H, Finset.mul_sum, mul_left_comm] using hz
  have hR : H = (∑ j, v j) * p + R := by
    simp only [H,R,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  have hdH : (p : ℤ) ∣ H := by
    apply hc.isCoprime.dvd_of_dvd_mul_left
    exact ⟨-S, by linarith [hsum]⟩
  have hdR : (p : ℤ) ∣ R := by
    rw [hR] at hdH
    exact (dvd_add_right (dvd_mul_left (p : ℤ) _)).mp hdH
  have hpp : (0 : ℤ) < p := by exact_mod_cast hp
  have hPP : (0 : ℤ) < P := by exact_mod_cast hP
  have hzero : v = 0 := by
    by_contra hv0
    have hh := hheight v hv hv0 hdR
    have hS : |S| ≤ ((∑ i, a i : ℕ) : ℤ) := abs_signed_sum_le a u hu
    have heq : (P : ℤ) * |H| = (p : ℤ) * |S| := by
      have e' : (P : ℤ) * H = -((p : ℤ) * S) := by linarith
      simpa [abs_mul, abs_of_pos hPP, abs_of_pos hpp] using congrArg abs e'
    change (((∑ i, a i : ℕ) : ℤ)+1) * p ≤ |H| at hh
    have hph : |H| ≤ (P : ℤ) * |H| := by
      simpa using (mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ P by omega) (abs_nonneg H))
    nlinarith [mul_le_mul_of_nonneg_left hS hpp.le]
  have hH : H = 0 := by simp [H,hzero]
  rw [hH, mul_zero, add_zero] at hsum
  have hu0 : u = 0 := hin u hu ((mul_eq_zero.mp hsum).resolve_left (ne_of_gt hpp))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun hu0 j
  · exact congrFun hzero j

theorem assemble (h : HasBlocks) (k : ℕ) : ∃ (n P : ℕ) (a : Fin n → ℕ),
    0 < P ∧ (∀ i, 0 < a i ∧ a i < 2*P) ∧ TernIndep a ∧
    (P : ℝ) ≤ (3/4 : ℝ)^k * 2^n := by
  induction k with
  | zero =>
    refine ⟨0,1,Fin.elim0,by decide, fun i => i.elim0,fun _ _ _ => Subsingleton.elim ..,?_⟩
    norm_num
  | succ k ih =>
    obtain ⟨n,P,a,hP,hb,ht,hr⟩ := ih
    obtain ⟨m,p,c,hp,hc,hcop,hsize,hheight⟩ := h ((∑ i, a i)+1) P (by omega) hP
    refine ⟨n+m,P*p,Fin.addCases (fun i => p*a i) (fun j => P*(p+c j)),
      Nat.mul_pos hP hp, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.addCases_left]
        exact ⟨Nat.mul_pos hp (hb j).1, by nlinarith [Nat.mul_lt_mul_of_pos_left (hb j).2 hp]⟩
      · simp only [Fin.addCases_right]
        exact ⟨Nat.mul_pos hP (by omega), by nlinarith [Nat.mul_lt_mul_of_pos_left (hc j) hP]⟩
    · apply glue_independent a c hP hp hcop ht
      simpa using hheight
    · have hs : (4:ℝ)*p ≤ 3 * 2^m := by exact_mod_cast hsize
      have hs' : (p:ℝ) ≤ (3/4:ℝ) * 2^m := by linarith
      have hmul := mul_le_mul hr hs' (by positivity) (by positivity)
      rw [Nat.cast_mul, pow_succ, pow_add]
      linarith

private theorem array_inj {n : ℕ} (a : Fin n → ℕ) (h : TernIndep a) : Function.Injective a := by
  classical
  intro i j hij
  by_contra ne
  let e (r : Fin n) : ℤ := (if r = i then 1 else 0) - (if r = j then 1 else 0)
  have he (r : Fin n) : |e r| ≤ 1 := by simp only [e]; split_ifs <;> decide
  have hs : (∑ r, e r * (a r : ℤ)) = 0 := by
    simp [e,sub_mul,Finset.sum_sub_distrib,ite_mul,hij]
  have he0 := congrFun (h e he hs) i
  simp [e,ne] at he0

private theorem sum_indicator {n : ℕ} (a : Fin n → ℕ) (ha : Function.Injective a)
    (S : Finset ℕ) (hS : S ⊆ Finset.univ.image a) :
    (∑ i, (if a i ∈ S then (1:ℤ) else 0) * (a i : ℤ)) = (S.sum id : ℕ) := by
  classical
  let F := Finset.univ.filter (fun i : Fin n => a i ∈ S)
  have hF : F.image a = S := by
    ext x
    constructor
    · rintro hx
      rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      rcases Finset.mem_image.mp (hS hx) with ⟨i,_,rfl⟩
      exact Finset.mem_image.mpr ⟨i,by simp [F,hx],rfl⟩
  have hsum : S.sum id = F.sum a := by
    rw [← hF, Finset.sum_image (fun x _ y _ hh => ha hh)]
    rfl
  rw [hsum]
  simp [F, Nat.cast_sum, Finset.sum_filter, ite_mul]

theorem array_to_set {n N : ℕ} (a : Fin n → ℕ) (h : TernIndep a)
    (hb : ∀ i, 0 < a i ∧ a i ≤ N) : ∃ A : Finset ℕ, A.card = n ∧
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let A := Finset.univ.image a
  have hin := array_inj a h
  refine ⟨A, by simp [A,Finset.card_image_of_injective _ hin], ?_, ?_⟩
  · rintro x hx
    rcases Finset.mem_image.mp hx with ⟨i,_,rfl⟩
    exact Finset.mem_Icc.mpr (hb i)
  · rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
    have hS' := Finset.mem_powerset.mp hS
    have hT' := Finset.mem_powerset.mp hT
    change S.sum id = T.sum id at eq
    let e (i : Fin n) : ℤ := (if a i ∈ S then 1 else 0) - (if a i ∈ T then 1 else 0)
    have he (i) : |e i| ≤ 1 := by simp only [e]; split_ifs <;> decide
    have hs : (∑ i, e i * (a i : ℤ)) = 0 := by
      simp only [e, sub_mul, Finset.sum_sub_distrib]
      rw [sum_indicator a hin S hS', sum_indicator a hin T hT', eq, sub_self]
    have heq := h e he hs
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ A
    · rcases Finset.mem_image.mp hx with ⟨i,_,rfl⟩
      have hi := congrFun heq i
      change (a i ∈ S) ↔ (a i ∈ T)
      by_cases h₁ : a i ∈ S <;> by_cases h₂ : a i ∈ T <;> simp [e,h₁,h₂] at hi ⊢
    · exact iff_of_false (fun h' => hx (hS' h')) (fun h' => hx (hT' h'))

theorem disproof_of_blocks (h : HasBlocks) :
    ¬ ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N := by
  rintro ⟨C,hC,hconj⟩
  have hc2 : (0 : ℝ) < C / 2 := by linarith
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).eventually_lt_const hc2).exists
  obtain ⟨n,P,a,hP,hb,hi,hsize⟩ := assemble h k
  obtain ⟨A,hcard,hsub,hin⟩ := array_to_set a hi (fun i => ⟨(hb i).1,(hb i).2.le⟩)
  have hc := hconj (2*P) A ⟨hsub,hin⟩ (by positivity)
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hh : (3/4:ℝ)^k < C/2 := hk
  nlinarith [mul_lt_mul_of_pos_right hh (show (0:ℝ) < 2^n by positivity)]

end E1Counter
