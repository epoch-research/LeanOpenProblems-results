import Submission.Prefix19
import Submission.Base

/-! Exact reindexing of a lower-slot residue class into the at most three integer slope layers. -/

open Finset

namespace Erdos66.SlopeLayers

/-- The representative of `s-r` modulo `q`, for `r < q`. -/
def opp (q s r : ℕ) := (s%q+q-r)%q

theorem opp_lt {q} (hq : 0<q) (s r) : opp q s r < q := Nat.mod_lt _ hq

theorem add_opp_modEq {q} (_hq : 0<q) (s) {r} (hr : r < q) : r + opp q s r ≡ s [MOD q] := by
  change (r + (s%q+q-r)%q)%q = s%q
  rw [Nat.add_mod_mod,Nat.add_sub_of_le (by omega : r ≤ s%q+q)]
  simp

theorem opp_eq_of_label {q k} (hq : 0<q) (_hk : 0<k) (hkq : k∣q) (s) {i j : ℕ}
    (hi : i < q) (hj : j < k) (hyp : i+j ≡ s [MOD k]) : opp q s i % k = j := by
  have h := ((add_opp_modEq hq s hi).of_dvd hkq).trans hyp.symm
  have hj' : opp q s i ≡ j [MOD k] := Nat.ModEq.add_left_cancel' i h
  exact Eq.trans hj' (Nat.mod_eq_of_lt hj)

/-- All ordered pairs on an integer layer `h` have lower label in this interval. -/
def lefts (k₁ k₂ h : ℕ) : Finset ℕ := Ico (h+1-k₂) (min k₁ (h+1))

@[simp] theorem mem_lefts {k₁ k₂ h i : ℕ} : i ∈ lefts k₁ k₂ h ↔
    i<k₁ ∧ i≤h ∧ h-i<k₂ := by
  simp only [lefts,mem_Ico,lt_min_iff]
  omega

/-- Actual auxiliary lower slots `r` whose two ordered slope labels have exact sum `h`.
We will use the theorem when `q` is one of `k₁,k₂` and the other divides it. -/
def hits (q k₁ k₂ s h : ℕ) :=
  (range q).filter fun r => r%k₁ + (opp q s r)%k₂ = h

@[simp] theorem mem_hits {q k₁ k₂ s h r : ℕ} : r∈hits q k₁ k₂ s h ↔
    r<q ∧ r%k₁ + (opp q s r)%k₂ = h := by simp [hits]

/-- No pair on the wrong congruence layer. -/
theorem hits_eq_empty {q k₁ k₂ k : ℕ} (hq : 0<q) (hk1 : k∣k₁) (hk2 : k∣k₂) (hkq : k∣q)
    {s h} (hneq : ¬ h ≡ s [MOD k]) : hits q k₁ k₂ s h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr,hh⟩ := mem_hits.mp hr
  apply hneq
  calc h ≡ r%k₁ + (opp q s r)%k₂ [MOD k] := by rw [hh]
       _ ≡ r + opp q s r [MOD k] := by
            exact Nat.ModEq.add (Nat.mod_mod_of_dvd r hk1 : r%k₁ ≡ r [MOD k])
                  (Nat.mod_mod_of_dvd _ hk2 : (opp q s r)%k₂ ≡ opp q s r [MOD k])
       _ ≡ s [MOD k] := (add_opp_modEq hq s hr).of_dvd hkq

/-- Exact correspondence between real slot representatives in `hits` and the integer interval
`lefts`. Allows both orientations (the larger period may be on either side). -/
theorem sum_hits_eq {A : Type*} [AddCommMonoid A] {q k₁ k₂ : ℕ} (hq : 0 < q)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (periods : (k₁=q ∧ k₂∣q) ∨ (k₂=q ∧ k₁∣q)) {s h : ℕ}
    (hs : h ≡ s [MOD min k₁ k₂]) (f : ℕ → ℕ → A) :
    (∑ r ∈ hits q k₁ k₂ s h, f (r%k₁) ((opp q s r)%k₂)) =
    ∑ i ∈ lefts k₁ k₂ h, f i (h-i) := by
  classical
  refine sum_nbij (fun r => r%k₁) ?mem ?inj ?surj ?term
  case mem =>
    intro r hr
    obtain ⟨_,he⟩ := mem_hits.mp hr
    rw [mem_lefts]
    have h1 := Nat.mod_lt r hk₁
    have h2 := Nat.mod_lt (opp q s r) hk₂
    omega
  case term =>
    intro r hr
    have H := (mem_hits.mp hr).2
    congr 1; omega
  case inj =>
    intro r hr r' hr' hh
    obtain ⟨hr,he⟩ := mem_hits.mp hr
    obtain ⟨hr',he'⟩ := mem_hits.mp hr'
    rcases periods with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] using hh
    · have hcomp : opp k₂ s r = opp k₂ s r' := by
        change r % k₁ = r' % k₁ at hh
        simp only [Nat.mod_eq_of_lt (opp_lt hq _ _)] at he he'
        omega
      apply Nat.ModEq.eq_of_lt_of_lt _ hr hr'
      apply Nat.ModEq.add_right_cancel' (opp k₂ s r)
      exact (add_opp_modEq hq s hr).trans (hcomp ▸ (add_opp_modEq hq s hr').symm)
  case surj =>
    intro i hi
    obtain ⟨hi,hi',h2⟩ := mem_lefts.mp hi
    rcases periods with ⟨rfl,d2⟩ | ⟨rfl,d1⟩
    · have hm := Nat.le_of_dvd hk₁ d2
      rw [Nat.min_eq_right hm] at hs
      have hc := opp_eq_of_label hq hk₂ d2 s hi h2 (by rwa [Nat.add_sub_of_le hi'] : i + (h-i) ≡ s [MOD k₂])
      exact ⟨i, mem_hits.mpr ⟨hi,by simpa [Nat.mod_eq_of_lt hi,hc] using Nat.add_sub_of_le hi'⟩,
        Nat.mod_eq_of_lt hi⟩
    · have hm := Nat.le_of_dvd hk₂ d1
      rw [Nat.min_eq_left hm] at hs
      let r := opp k₂ s (h-i)
      have hr := opp_lt hq s (h-i)
      have hr1 : r%k₁ = i := opp_eq_of_label hq hk₁ d1 s h2 hi
        (by simpa only [Nat.sub_add_cancel hi'] using hs)
      have hr2 : opp k₂ s r % k₂ = h-i := opp_eq_of_label hq hq dvd_rfl s hr h2
        (by simpa only [Nat.add_comm] using add_opp_modEq hq s h2)
      exact ⟨r,mem_hits.mpr ⟨hr,by rw [hr1,hr2,Nat.add_sub_of_le hi']⟩,hr1⟩


/-- The `natLayer` finite set used by the rolling sign tables, written without requiring a
particular sign-table implementation. -/
def pairLayer (A B h : ℕ) : Finset (ℕ×ℕ) :=
  ((range A) ×ˢ (range B)).filter fun e => e.1 + e.2 = h

@[simp] theorem mem_pairLayer {k₁ k₂ h i j : ℕ} : (i,j)∈pairLayer k₁ k₂ h ↔
    i<k₁ ∧ j<k₂ ∧ i+j=h := by
  simp [pairLayer, and_assoc]

/-- Replacing a natural first-coordinate sum on an antidiagonal by the full ordered-pair form
of the sign-table lemmas. -/
theorem sum_lefts_eq_pairLayer {T : Type*} [AddCommMonoid T] (A B h : ℕ) (f : ℕ → ℕ → T) :
    (∑ i ∈ lefts A B h, f i (h-i)) = ∑ e∈pairLayer A B h, f e.1 e.2 := by
  classical
  apply sum_nbij (fun i => (i,h-i))
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_lefts.mp hi
    exact mem_pairLayer.mpr ⟨h1,h3,Nat.add_sub_of_le h2⟩
  · exact fun a _ b _ hab => congrArg Prod.fst hab
  · rintro ⟨i,j⟩ hn
    obtain ⟨hi,hj,he⟩ := mem_pairLayer.mp hn
    exact ⟨i,mem_lefts.mpr ⟨hi,by omega,by omega⟩,by simp [← he]⟩
  · intro i _; rfl

/-- At most three sum values occur in one lower residue layer when the periods are equal
or one divides the other and their ratio is at most two. -/
theorem card_sum_image_le_three {q k₁ k₂ : ℕ} (hk₁ : 0<k₁) (hk₂ : 0<k₂)
    (periods : (k₁=q ∧ k₂∣q) ∨ (k₂=q ∧ k₁∣q))
    (hqk : q ≤ 2*(min k₁ k₂)) (s : ℕ) :
    ((range q).image (fun r => r%k₁ + (opp q s r)%k₂)).card ≤ 3 := by
  set k := min k₁ k₂
  have hp : 0<q := by rcases periods with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have hk : 0<k := lt_min hk₁ hk₂
  have hs : (k=q ∨ k∣q) ∧ k∣k₁ ∧ k∣k₂ := by
    rcases periods with ⟨rfl,d2⟩|⟨rfl,d1⟩
    · simp [k,Nat.min_eq_right (Nat.le_of_dvd hk₁ d2),d2]
    · simp [k,Nat.min_eq_left (Nat.le_of_dvd hk₂ d1),d1]
  have hkq : k∣q := hs.1.elim (fun h => h ▸ dvd_rfl) id
  have hsize : k₁+k₂≤3*k := by
    rcases periods with ⟨rfl,d2⟩|⟨rfl,d1⟩
    · have hkk : k=k₂ := Nat.min_eq_right (Nat.le_of_dvd hk₁ d2)
      omega
    · have hkk : k=k₁ := Nat.min_eq_left (Nat.le_of_dvd hk₂ d1)
      omega
  let H := fun r => r%k₁ + (opp q s r)%k₂
  let f := fun t => s%k + t*k
  have hsub : (range q).image H ⊆ (range 3).image f := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    have he : H r ≡ s [MOD k] := by
      exact ((Nat.ModEq.add (Nat.mod_mod_of_dvd _ hs.2.1 : r%k₁ ≡ r [MOD k])
        (Nat.mod_mod_of_dvd _ hs.2.2 : (opp q s r)%k₂ ≡ opp q s r [MOD k]))).trans
        ((add_opp_modEq hp s (mem_range.mp hr)).of_dvd hkq)
    refine mem_image.mpr ⟨H r / k,mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr ?_),?_⟩
    · have h1 := Nat.mod_lt r hk₁
      have h2 := Nat.mod_lt (opp q s r) hk₂
      dsimp [H]; omega
    · dsimp [f]
      rw [←(show (H r)%k=s%k from he), Nat.mul_comm, Nat.mod_add_div]
  exact (card_le_card hsub).trans (by simpa using card_image_le (f:=f) (s:=range 3))

/-- Discrepancy on exact integer layers implies discrepancy on the actual cyclic label average:
there are at most three relevant layers.  `f i j` may in particular contain a phase depending
on `i+j`; the hypothesis only compares each *exact* integer layer to its cardinality. -/
theorem full_label_error_le {q k₁ k₂ : ℕ} (hk₁ : 0<k₁) (hk₂ : 0<k₂)
    (periods : (k₁=q ∧ k₂∣q) ∨ (k₂=q ∧ k₁∣q)) (hqk : q ≤ 2*(min k₁ k₂))
    (s : ℕ) (f : ℕ → ℕ → ℝ) (E : ℝ) (hE : 0≤E)
    (he : ∀ h, |(∑ e∈pairLayer k₁ k₂ h, f e.1 e.2) - (pairLayer k₁ k₂ h).card| ≤ E) :
    |(∑ r∈range q, f (r%k₁) ((opp q s r)%k₂)) - q| ≤ 3*E := by
  classical
  let H := fun r => r%k₁ + (opp q s r)%k₂
  let T := (range q).image H
  let g := fun r => f (r%k₁) ((opp q s r)%k₂)-1
  have hq : 0<q := by rcases periods with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have ha : ∀ h ∈ T, |∑ r∈hits q k₁ k₂ s h, g r| ≤ E := by
    intro h hh
    have hs : h ≡ s [MOD min k₁ k₂] := by
      obtain ⟨r,hr,heq⟩ := mem_image.mp hh
      by_contra hne
      have hsem : hits q k₁ k₂ s h = ∅ := by
        rcases periods with ⟨rfl,d2⟩|⟨rfl,d1⟩
        · rw [Nat.min_eq_right (Nat.le_of_dvd hk₁ d2)] at hne
          exact hits_eq_empty hq d2 dvd_rfl d2 hne
        · rw [Nat.min_eq_left (Nat.le_of_dvd hk₂ d1)] at hne
          exact hits_eq_empty hq dvd_rfl d1 d1 hne
      have : r∈hits q k₁ k₂ s h := mem_hits.mpr ⟨mem_range.mp hr, heq⟩
      simp [hsem] at this
    have heq := sum_hits_eq (s:=s) (h:=h) hq hk₁ hk₂ periods hs (fun i j => f i j-1)
    rw [sum_lefts_eq_pairLayer k₁ k₂ h (fun i j => f i j-1)] at heq
    dsimp only [g]
    rw [heq,sum_sub_distrib]
    simpa using he h
  have hf : (∑ r∈range q, g r) = ∑ h∈T, ∑ r∈hits q k₁ k₂ s h,g r := by
    exact (sum_fiberwise_of_maps_to (s:=range q) (t:=T) (g:=H) (fun r hr => mem_image_of_mem H hr) g).symm
  have hf' : (∑ r∈range q, g r) = (∑ r∈range q, f (r%k₁) ((opp q s r)%k₂)) - q := by
    simp [g,sum_sub_distrib]
  rw [← hf', hf]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈T, E := sum_le_sum ha
    _ = T.card*E := by simp
    _ ≤ 3*E := by
      grw [show (T.card:ℝ)≤3 by exact_mod_cast card_sum_image_le_three hk₁ hk₂ periods hqk s]


/-- Lift a complete label-layer estimate to the full free lower prefix, with no rounding. -/
theorem lower_label_error_le {k₁ k₂ q L s : ℕ} (hk₁ : 0<k₁) (hk₂ : 0<k₂)
    (periods : (k₁=q ∧ k₂∣q) ∨ (k₂=q ∧ k₁∣q)) (hqk : q ≤ 2*(min k₁ k₂)) (hqL : q∣L)
    (f : ℕ → ℕ → ℝ) (E : ℝ) (hE : 0≤E)
    (he : ∀ h, |(∑ e∈pairLayer k₁ k₂ h, f e.1 e.2) - (pairLayer k₁ k₂ h).card| ≤ E) :
    |(∑ r∈range L, f (r%k₁) ((s+L-r)%L%k₂)) - L| ≤ (L : ℝ) / q * (3*E) := by
  classical
  have hq : 0<q := by rcases periods with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have hq₁ : k₁∣q := periods.elim (fun h => h.1 ▸ dvd_rfl) (fun h => h.2)
  have hq₂ : k₂∣q := periods.elim (fun h => h.2) (fun h => h.1 ▸ dvd_rfl)
  let g := fun r => f (r%k₁) ((opp q s r)%k₂)
  have hrew (r) (hr : r∈range L) : f (r%k₁) ((s+L-r)%L%k₂) = g (r%q) := by
    rw [CRV.complementary_residue_label hk₂ hq₂ hqL (mem_range.mp hr)]
    simp [g,opp,Nat.mod_mod_of_dvd _ hq₂,Nat.mod_mod_of_dvd _ hq₁]
  rw [sum_congr rfl hrew,CRV.sum_range_mod_of_dvd hq hqL g]
  have heq : (L:ℝ)/q*q=L := div_mul_cancel₀ _ (by positivity)
  have hv := full_label_error_le hk₁ hk₂ periods hqk s f E hE he
  change _ ≤ _ at hv
  calc
    _ = (L:ℝ)/q * |(∑ r∈range q,g r) - q| := by
      calc
        _ = |((L:ℝ)/q)*((∑ r∈range q,g r)-q)| := by rw [mul_sub,heq]
        _ = _ := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(L:ℝ)/(q:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem sum_zmod_val_eq_range {T : Type*} [AddCommMonoid T] {L : ℕ} [NeZero L] (f : ℕ → T) :
    (∑ x : ZMod L, f x.val) = ∑ r∈range L,f r := by
  classical
  apply sum_nbij ZMod.val
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun x _ y _ h => ZMod.val_injective _ h
  · intro r hr
    exact ⟨(r:ZMod L),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hr)⟩
  · intro i _; rfl

theorem zmod_val_sub {L} [NeZero L] (s r : ZMod L) : (s-r).val = (s.val+L-r.val)%L := by
  have hr := ZMod.val_lt r
  have h : ((s.val+L-r.val:ℕ):ZMod L) = s-r := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  rw [← h,ZMod.val_natCast]

/-- Full lower mean on the actual project's `Model.label`s. This is the statement to combine
with uniform CRV sign-table estimates and product-chart fiber counts. -/
theorem model_zmod_prefix_error (M : Roll.Model) (t u : ℕ) {q L : ℕ} [NeZero L]
    (periods : (M.k t=q ∧ M.k u∣q) ∨ (M.k u=q ∧ M.k t∣q))
    (hqk : q ≤ 2*(min (M.k t) (M.k u))) (hqL : q∣L) (s : ZMod L)
    (f : ℕ → ℕ → ℝ) (E : ℝ) (hE : 0≤E)
    (he : ∀ h, |(∑ e∈pairLayer (M.k t) (M.k u) h, f e.1 e.2) - (pairLayer (M.k t) (M.k u) h).card| ≤ E) :
    |(∑ r : ZMod L, f (M.label t r.val) (M.label u (s-r).val)) - L| ≤ (L : ℝ)/q * (3*E) := by
  simp_rw [Roll.Model.label,zmod_val_sub]
  change |(∑ r : ZMod L, (fun i:ℕ => f (i% M.k t) ((s.val+L-i)%L%M.k u)) r.val) - L| ≤ _
  rw [sum_zmod_val_eq_range (L:=L) (fun i:ℕ => f (i% M.k t) ((s.val+L-i)%L%M.k u))]
  exact lower_label_error_le (M.k_pos t) (M.k_pos u) periods hqk hqL f E hE he

end Erdos66.SlopeLayers
#print axioms Erdos66.SlopeLayers.model_zmod_prefix_error
