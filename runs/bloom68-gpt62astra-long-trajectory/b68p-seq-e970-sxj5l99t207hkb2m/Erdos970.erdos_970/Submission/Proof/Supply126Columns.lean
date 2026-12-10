import Submission.Proof.Supply126Dyad
import Submission.Proof.Supply126Names

/-! # Counting the actual extra numerical columns, without multiplicity -/
namespace Erdos970.Research.Supply126
open Finset Real
noncomputable section

/-- Lower endpoint of the full dyad containing a positive prime. -/
def base (q : ℕ) : ℕ := 2^q.log2
theorem base_pos (q : ℕ) : 0 < base q := pow_pos (by decide) _
theorem in_prime_dyad {q : ℕ} (hq : q ≠ 0) : base q ≤ q ∧ q < 2*base q :=
  ⟨Nat.log2_self_le hq,by simpa [base,pow_succ,mul_comm] using Nat.lt_log2_self (n := q)⟩

/-- A real-cut annulus. The squarefree/target/defect tests are done on the
stripped integer `v`, with physical cofactor `u=t*v`. -/
def annulus (T D S : Finset ℕ) (r : ℕ) (z W : ℝ) : Finset ℕ := by
  classical exact (Ioc 0 ⌊z*W⌋₊).filter fun v => z < v ∧ Squarefree v ∧ Free T v ∧ Free D v ∧ r ≤ (marks S v).card

theorem mem_annulus {T D S : Finset ℕ} {r v : ℕ} {z W : ℝ} (hz : 0 ≤ z) :
    v ∈ annulus T D S r z W ↔ z < v ∧ (v:ℝ) ≤ z*W ∧ Squarefree v ∧ Free T v ∧ Free D v ∧ r ≤ (marks S v).card := by
  classical
  simp only [annulus,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hv,hfloor⟩,hlt,h⟩; exact ⟨hlt,(Nat.le_floor_iff' hv.ne').mp hfloor,h⟩
  · rintro ⟨hlt,hle,h⟩; have hv : 0 < v := Nat.cast_pos.mp (hz.trans_lt hlt)
    exact ⟨⟨hv,(Nat.le_floor_iff' hv.ne').mpr hle⟩,hlt,h⟩

def fibers (T D S : Finset ℕ) (r : ℕ) (X W : ℝ) (q t : ℕ) :=
  annulus T D S r (X / (base q : ℝ) / t) W

def names (T D S Q P : Finset ℕ) (r : ℕ) (X W : ℝ) : Finset Name :=
  (Q ×ˢ P).biUnion fun i => (fibers T D S r X W i.1 i.2).image fun v => (i.1,i.2,v)

theorem mem_names {T D S Q P : Finset ℕ} {r : ℕ} {X W : ℝ} {a : Name} :
    a ∈ names T D S Q P r X W ↔ a.1 ∈ Q ∧ a.2.1 ∈ P ∧ a.2.2 ∈ fibers T D S r X W a.1 a.2.1 := by
  obtain ⟨q,t,v⟩ := a; simp [names]

def extra (T D S Q P : Finset ℕ) (r : ℕ) (X W : ℝ) : Finset ℕ :=
  (names T D S Q P r X W).image column

theorem eligible_name {T D S Q P : Finset ℕ} {r : ℕ} {X W : ℝ} (hX : 0 ≤ X) {a : Name}
    (h : a ∈ names T D S Q P r X W) : Eligible T D S Q P r a := by
  obtain ⟨hq,ht,hv⟩ := mem_names.mp h
  obtain ⟨_,_,sf,hT,hD,many⟩ := (mem_annulus (by positivity : 0 ≤ X/(base a.1:ℝ)/a.2.1)).mp hv
  exact ⟨hq,ht,sf,hT,hD,many⟩

/-- Exact factor-pair accounting, valid for *any* test weight, including a
right-column expansion using the canonical designation. -/
theorem extra_sum {T D S Q P : Finset ℕ} (b : Banks T D S Q P) (r : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (W : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ extra T D S Q P r X W, f j =
      ∑ q ∈ Q, ∑ t ∈ P, ∑ v ∈ fibers T D S r X W q t, f (q*(t*v)) := by
  rw [extra,sum_image (fun a ha a' ha' => column_inj b (eligible_name hX ha) (eligible_name hX ha'))]
  rw [names,sum_biUnion, sum_product]
  · refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
    rw [sum_image (fun _ _ _ _ h => congrArg (fun a : Name => a.2.2) h)]; rfl
  · intro i _ i' _ hne
    refine disjoint_left.mpr fun a ha ha' => hne ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,h⟩ := mem_image.mp ha'
    exact (congrArg (fun a : Name => (a.1,a.2.1)) h).symm

theorem extra_card {T D S Q P : Finset ℕ} (b : Banks T D S Q P) (r : ℕ) {X : ℝ} (hX : 0 ≤ X) (W : ℝ) :
    (extra T D S Q P r X W).card = ∑ q ∈ Q, ∑ t ∈ P, (fibers T D S r X W q t).card := by
  exact_mod_cast (by simpa only [sum_const,nsmul_eq_mul,mul_one] using extra_sum b r hX W (fun _ => 1) :
    ((extra T D S Q P r X W).card:ℝ) = ∑ q ∈ Q, ∑ t ∈ P, ((fibers T D S r X W q t).card:ℝ))

theorem extra_spec {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r j : ℕ} {X W : ℝ}
    (hX : 0 ≤ X) (hj : j ∈ extra T D S Q P r X W) : Squarefree j ∧ X < j ∧ (j:ℝ) ≤ 2*X*W := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  have ha' := eligible_name hX ha
  obtain ⟨hq,ht,hv⟩ := mem_names.mp ha
  obtain ⟨hlo,hhi,_⟩ := (mem_annulus (by positivity : 0 ≤ X/(base a.1:ℝ)/a.2.1)).mp hv
  have ht₀ : (0:ℝ) < a.2.1 := by exact_mod_cast b.pole_pos ht
  have hQ : (0:ℝ) < base a.1 := by exact_mod_cast base_pos a.1
  obtain ⟨ql,qu⟩ := in_prime_dyad (b.targetPrime _ (b.targets hq)).ne_zero
  have hv₀ := Nat.cast_nonneg (α := ℝ) a.2.2
  refine ⟨column_sf b ha',?_,?_⟩ <;> simp only [column,Nat.cast_mul]
  · rw [div_lt_iff₀ ht₀,div_lt_iff₀ hQ] at hlo
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ql : (base a.1:ℝ) ≤ a.1) (mul_nonneg ht₀.le hv₀)
    linarith only [hlo,h]
  · have h := mul_le_mul_of_nonneg_left hhi (mul_nonneg hQ.le ht₀.le)
    have he : (base a.1:ℝ)*a.2.1*(X/base a.1/a.2.1*W)=X*W := by field_simp
    rw [he] at h
    have hb := mul_le_mul_of_nonneg_right (show (a.1:ℝ) ≤ 2*base a.1 by exact_mod_cast qu.le) (mul_nonneg ht₀.le hv₀)
    linarith only [h,hb]

def phiMass (J : Finset ℕ) : ℝ := ∑ j ∈ J, (j.totient:ℝ)⁻¹

theorem extra_harmonic {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r : ℕ} {X W c : ℝ} (hX : 0 ≤ X)
    (supply : ∀ q ∈ Q, ∀ t ∈ P, c ≤ recip (fibers T D S r X W q t)) :
    recip Q * recip P * c ≤ phiMass (extra T D S Q P r X W) := by
  unfold phiMass; rw [extra_sum b r hX]
  calc _ = ∑ q ∈ Q, ∑ t ∈ P, ((q:ℝ)⁻¹*(t:ℝ)⁻¹)*c := by simp [recip,← sum_mul,← mul_sum,mul_assoc]
       _ ≤ ∑ q ∈ Q, ∑ t ∈ P, ((q:ℝ)⁻¹*(t:ℝ)⁻¹)*recip (fibers T D S r X W q t) :=
         sum_le_sum fun q hq => sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (supply q hq t ht) (by positivity)
       _ ≤ _ := by
         refine sum_le_sum fun q hq => sum_le_sum fun t ht => ?_
         rw [recip,mul_sum]; refine sum_le_sum fun v hv => ?_
         have hp : 0 < q*(t*v) := ((column_sf b (eligible_name hX (a := (q,t,v)) (mem_names.mpr ⟨hq,ht,hv⟩))).ne_zero).bot_lt
         simpa [Nat.cast_mul,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using
           inv_anti₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp) : (0:ℝ)< _) (Nat.cast_le.mpr (Nat.totient_le (q*(t*v))))

end
end Erdos970.Research.Supply126
