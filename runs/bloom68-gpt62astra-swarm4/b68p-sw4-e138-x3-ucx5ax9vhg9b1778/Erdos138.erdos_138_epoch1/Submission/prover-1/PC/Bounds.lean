import FormalConjecturesUtil

/-! # Passing from a sparse sequence of interval certificates to the root limit -/
namespace PC
open Filter Finset

/-- Two-color avoidance on the ordinary zero-based interval. -/
def Avoid (k N : ℕ) : Prop := ∃ C : ℕ → Bool, ∀ a d, 0 < d → a+(k-1)*d < N →
    ∀ shade : Bool, ∃ j : Fin k, C (a+j.val*d) ≠ shade

private def guarantee (k : ℕ) : Set ℕ :=
  {N | ∀ C : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength C k}

private noncomputable def vdW (k : ℕ) := sInf (guarantee k)

private theorem monoAP_of_seq {N k r a d : ℕ} {C : Finset.Icc 1 N → Fin r}
    (u : Fin k → Finset.Icc 1 N) (c : Fin r) (hd : 0 < d)
    (hu : ∀ i, (u i : ℕ) = a + i.val * d) (hc : ∀ i, C (u i) = c) :
    ContainsMonoAPofLength C k := by
  let v : Fin k → ℕ := fun i => a + i.val * d
  have hvr : ((·.val) '' Set.range u : Set ℕ) = Set.range v := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hu i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨u i, ⟨i, rfl⟩, hu i⟩
  have hv : Function.Injective v := by
    intro x y h
    apply Fin.ext
    change a + x.val * d = a + y.val * d at h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  refine ⟨c, Set.range u, ?_, ?_⟩
  · change ((fun x : Finset.Icc 1 N => x.val) '' Set.range u).IsAPOfLength _
    rw [hvr]
    refine ⟨a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.ofInjective v hv), ENat.card_eq_coe_fintype_card]
      simp
    · ext m
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [v]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [v]⟩
  · rintro _ ⟨i, rfl⟩
    exact hc i

private theorem guarantee_nonempty (k : ℕ) : (guarantee k).Nonempty := by
  classical
  obtain ⟨ι, fi, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let := fi
  let N := 1 + Fintype.card ι * k
  let E (v : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by
      simp only [N, Nat.add_le_add_iff_left]
      calc
        ∑ i, (v i).val ≤ ∑ _ : ι, k := Finset.sum_le_sum fun i _ => (v i).isLt.le
        _ = _ := by simp⟩⟩
  refine ⟨N, ?_⟩
  intro C
  obtain ⟨l, c, hl⟩ := hHJ fun v => C (E v)
  let d : ℕ := ∑ i, if l.idxFun i = none then 1 else 0
  let b : ℕ := ∑ i, ((l.idxFun i).map Fin.val).getD 0
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    dsimp [d]
    exact Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [hi]⟩
  apply monoAP_of_seq (a := 1 + b) (d := d) (fun j => E (l j)) c hd _ hl
  intro j
  change 1 + ∑ i, (l j i).val = (1 + b) + j.val * d
  simp only [add_assoc, Nat.add_left_cancel_iff, b, d, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hi]

private theorem containsMonoAP_of_restrict {r k : ℕ} {s t : Set ℕ} (hst : s ⊆ t)
    (C : t → Fin r) :
    ContainsMonoAPofLength (fun x : s => C (Set.inclusion hst x)) k → ContainsMonoAPofLength C k := by
  rintro ⟨c, A, hA, hC⟩
  refine ⟨c, Set.inclusion hst '' A, ?_, ?_⟩
  · rw [Set.image_image]
    exact hA
  · rintro _ ⟨x, hx, rfl⟩
    exact hC x hx

private theorem guarantee_mono {k M N : ℕ} (h : M ≤ N) (hm : M ∈ guarantee k) :
    N ∈ guarantee k := by
  let s : Set ℕ := Finset.Icc 1 M
  let t : Set ℕ := Finset.Icc 1 N
  have hst : s ⊆ t := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans h⟩
  intro C
  exact containsMonoAP_of_restrict hst C (hm fun x => C (Set.inclusion hst x))

private theorem extract_seq {k N : ℕ} (hk : 1 < k) (C : Icc 1 N → Fin 2)
    (hC : ContainsMonoAPofLength C k) :
    ∃ a d : ℕ, ∃ b : Fin 2, 0 < d ∧ ∀ i < k,
      ∃ x : Icc 1 N, x.val = a + i*d ∧ C x = b := by
  rcases hC with ⟨b,A,⟨a,d,hcard,had⟩,hcol⟩
  change (fun x : Icc 1 N => x.val) '' A = _ at had
  change ENat.card ((fun x : Icc 1 N => x.val) '' A) = _ at hcard
  have hd : 0 < d := by
    by_contra! hz
    have hdz : d = 0 := by omega
    have heq : ((fun x : Icc 1 N => x.val) '' A) = {a} := by
      rw [had]
      ext n
      simp [hdz, Set.mem_singleton_iff, eq_comm]
      intro _
      exact ⟨0, by exact_mod_cast (show 0 < k by omega)⟩
    rw [heq] at hcard
    simp at hcard
    have : k = 1 := by exact_mod_cast hcard.symm
    omega
  refine ⟨a,d,b,hd, ?_⟩
  intro i hi
  have hx : a+i*d ∈ (fun x : Icc 1 N => x.val) '' A := by
    rw [had]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x,hx,hval⟩ := hx
  exact ⟨x, hval, hcol x hx⟩

private theorem lt_vdW {n k N : ℕ} (hk : 1 < k) (hn : n ≤ k) (hA : Avoid n N)
    (M : ℕ) (hM : M ≤ N) : M < vdW k := by
  obtain ⟨f,hf⟩ := hA
  by_contra! hc
  have hG : M ∈ guarantee k := guarantee_mono hc (Nat.sInf_mem (guarantee_nonempty k))
  let C (x : Icc 1 M) : Fin 2 := if f (x.val-1) then 1 else 0
  obtain ⟨a,d,b,hd,hc'⟩ := extract_seq hk C (hG C)
  obtain ⟨x,hx,_⟩ := hc' 0 (by omega)
  have hapos := (mem_Icc.mp x.2).1
  simp only [Nat.zero_mul, Nat.add_zero] at hx
  obtain ⟨y,hy,_⟩ := hc' (k-1) (by omega)
  have hy' := (mem_Icc.mp y.2).2
  have hlast : (a-1)+(n-1)*d < N := by
    have : (n-1)*d ≤ (k-1)*d := by gcongr
    omega
  obtain ⟨j,hj⟩ := hf (a-1) d hd hlast (decide (b=1))
  obtain ⟨z,hz,hb⟩ := hc' j.val (j.isLt.trans_le hn)
  have hz' : z.val-1 = a-1+j.val*d := by omega
  change (if f (z.val-1) then (1:Fin 2) else 0) = b at hb
  rw [hz'] at hb
  cases he : f (a-1+j.val*d) <;> simp_all

/-- It suffices to construct the colorings at sixteenth-power lengths; the gap to the
next such power is a bounded factor, absorbed into the arbitrary rate parameter. -/
theorem limit_from_powers
    (h : ∀ A : ℕ, 0 < A → ∀ᶠ n : ℕ in atTop, Avoid (n^16) (2^(A*(n^16)))) :
    atTop.Tendsto (fun k => ((sInf ({N | ∀ C : Icc 1 N → Fin 2,
      ContainsMonoAPofLength C k} : Set ℕ) : ℕ) : ℝ)^(1/(k : ℝ))) atTop := by
  change atTop.Tendsto (fun k => (vdW k : ℝ)^(1/(k:ℝ))) atTop
  apply tendsto_atTop.mpr
  intro z
  obtain ⟨b,hzb⟩ := exists_nat_ge z
  let A := (b+1)*2^16
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (h A hA)
  filter_upwards [eventually_ge_atTop ((n₀+2)^16)] with k hk
  let n := Nat.findGreatest (fun j => j^16 ≤ k) k
  have lepow (i : ℕ) : i ≤ i^16 := Nat.le_self_pow (by decide) i
  have hbound (i : ℕ) (hi : i^16 ≤ k) : i ≤ n := Nat.le_findGreatest (lepow i |>.trans hi) hi
  have hn : n₀+2 ≤ n := hbound _ hk
  have hn16 : n^16 ≤ k := Nat.findGreatest_spec (P:=fun j => j^16 ≤ k) (Nat.zero_le k) (by simp)
  have hnext : k < (n+1)^16 := lt_of_not_ge (fun h' => (Nat.not_succ_le_self n) (hbound _ h'))
  have hratio : k ≤ 2^16*n^16 := hnext.le.trans <| by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have he : b*k ≤ A*n^16 := by
    dsimp [A]; calc _ ≤ (b+1)*(2^16*n^16) := by gcongr; omega
                   _ = _ := by ring
  have hM : b^k ≤ 2^(A*n^16) := calc
    _ ≤ (2^b)^k := Nat.pow_le_pow_left b.lt_two_pow_self.le _
    _ = 2^(b*k) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have hk' : 1 < k := by have := lepow n; omega
  have hbW := lt_vdW hk' hn16 (hn₀ n (by omega)) (b^k) hM
  apply hzb.trans
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast (show 0 < k by omega)), Real.rpow_natCast]
  exact_mod_cast hbW.le
end PC
#print axioms PC.limit_from_powers
