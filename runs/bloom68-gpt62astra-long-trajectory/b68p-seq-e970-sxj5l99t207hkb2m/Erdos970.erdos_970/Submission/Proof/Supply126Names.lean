import Submission.Proof.Supply126Count

/-! # Numerical columns and their canonical designated primes

A name is `(q,t,v)` with value `q*(t*v)`. Use the pole set `{1}` for
no defect, or a subset of the defect bank for a forced defect. The exclusion
of the *entire* banks from `v` is independent of the downstream pole masks.
-/
namespace Erdos970.Research.Supply126
open Finset
noncomputable section

abbrev Name := ℕ × ℕ × ℕ
def column (a : Name) : ℕ := a.1*(a.2.1*a.2.2)
def slots (S : Finset ℕ) (r v : ℕ) : List ℕ := ((marks S v).sort (· ≥ ·)).take r
def remainder (S : Finset ℕ) (r v : ℕ) : ℕ := v / (slots S r v).prod

/-- All metadata are numerical, not part of a CRT word or an owner tag. -/
structure Banks (T D S Q P : Finset ℕ) : Prop where
  targetPrime : ∀ p ∈ T, p.Prime
  defectPrime : ∀ p ∈ D, p.Prime
  slotPrime : ∀ p ∈ S, p.Prime
  targets : Q ⊆ T
  poles : P = {1} ∨ P ⊆ D
  separate : Disjoint T D
  slotsTarget : Disjoint S T
  slotsDefect : Disjoint S D

structure Eligible (T D S Q P : Finset ℕ) (r : ℕ) (a : Name) : Prop where
  target : a.1 ∈ Q
  pole : a.2.1 ∈ P
  sf : Squarefree a.2.2
  targetFree : Free T a.2.2
  defectFree : Free D a.2.2
  many : r ≤ (marks S a.2.2).card

variable {T D S Q P : Finset ℕ} {r : ℕ}

private theorem pole_cases (b : Banks T D S Q P) {t : ℕ} (ht : t ∈ P) : t=1 ∨ t ∈ D := by
  rcases b.poles with h | h
  · exact Or.inl (mem_singleton.mp (h ▸ ht))
  · exact Or.inr (h ht)

theorem Banks.pole_pos (b : Banks T D S Q P) {t : ℕ} (ht : t ∈ P) : 0 < t :=
  (pole_cases b ht).elim (fun h => h ▸ Nat.one_pos) fun h => (b.defectPrime _ h).pos

private theorem target_not_pole (b : Banks T D S Q P) {q t : ℕ} (hq : q ∈ T) (ht : t ∈ P) : ¬ q ∣ t := by
  rcases pole_cases b ht with rfl | hd
  · exact (b.targetPrime _ hq).not_dvd_one
  · intro h
    have he := ((b.defectPrime _ hd).dvd_iff_eq (b.targetPrime _ hq).ne_one).mp h
    exact disjoint_left.mp b.separate hq (he ▸ hd)

/-- The target can be read off even when it is smaller than several factors
of the cofactor. No largest-factor rule for targets. -/
theorem target_recovery (b : Banks T D S Q P) {a : Name} (h : Eligible T D S Q P r a)
    {p : ℕ} (hp : p ∈ T) : p ∣ column a ↔ p=a.1 := by
  have hh := b.targetPrime _ hp
  rw [column,hh.dvd_mul,hh.dvd_mul, (b.targetPrime _ (b.targets h.target)).dvd_iff_eq hh.ne_one]
  simp [target_not_pole b hp h.pole,h.targetFree _ hp,eq_comm]

theorem defect_recovery (b : Banks T D S Q P) (forced : P ⊆ D) {a : Name}
    (h : Eligible T D S Q P r a) {p : ℕ} (hp : p ∈ D) : p ∣ column a ↔ p=a.2.1 := by
  have hh := b.defectPrime _ hp
  have hn : ¬ p ∣ a.1 := by
    intro hd
    have he := ((b.targetPrime _ (b.targets h.target)).dvd_iff_eq hh.ne_one).mp hd
    exact disjoint_left.mp b.separate (he ▸ b.targets h.target) hp
  rw [column,hh.dvd_mul,hh.dvd_mul,(b.defectPrime _ (forced h.pole)).dvd_iff_eq hh.ne_one]
  simp [hn,h.defectFree _ hp,eq_comm]

theorem column_inj (b : Banks T D S Q P) {a a' : Name} (h : Eligible T D S Q P r a)
    (h' : Eligible T D S Q P r a') (e : column a = column a') : a=a' := by
  have eq : a.1=a'.1 := (target_recovery b h' (b.targets h.target)).mp
    (e ▸ dvd_mul_right a.1 (a.2.1*a.2.2))
  have et : a.2.1=a'.2.1 := by
    rcases b.poles with one | forced
    · exact (mem_singleton.mp (one ▸ h.pole)).trans (mem_singleton.mp (one ▸ h'.pole)).symm
    · exact (defect_recovery b forced h' (forced h.pole)).mp (e ▸
        (dvd_mul_right a.2.1 a.2.2).trans (dvd_mul_left ..))
  unfold column at e
  rw [← eq,← et] at e
  exact Prod.ext eq (Prod.ext et (Nat.eq_of_mul_eq_mul_left (b.pole_pos h.pole)
    (Nat.eq_of_mul_eq_mul_left (b.targetPrime _ (b.targets h.target)).pos e)))

theorem column_sf (b : Banks T D S Q P) {a : Name} (h : Eligible T D S Q P r a) :
    Squarefree (column a) := by
  have hp := b.targetPrime _ (b.targets h.target)
  apply Nat.squarefree_mul_iff.mpr
  refine ⟨hp.coprime_iff_not_dvd.mpr ?_,hp.squarefree,?_⟩
  · rw [hp.dvd_mul]; exact not_or.mpr ⟨target_not_pole b (b.targets h.target) h.pole,h.targetFree _ (b.targets h.target)⟩
  rcases pole_cases b h.pole with one | forced
  · simpa only [one,one_mul] using h.sf
  · have ht := b.defectPrime _ forced
    exact Nat.squarefree_mul_iff.mpr ⟨ht.coprime_iff_not_dvd.mpr (h.defectFree _ forced),ht.squarefree,h.sf⟩

/-- The slot readout on the whole column is the same as on the stripped
cofactor. Thus `take r` really designates the largest allowed divisors. -/
theorem marks_column (b : Banks T D S Q P) {a : Name} (h : Eligible T D S Q P r a) :
    marks S (column a) = marks S a.2.2 := by
  ext p; simp only [marks,mem_filter]; apply and_congr_right; intro hp
  have pp := b.slotPrime _ hp
  have hq : ¬ p ∣ a.1 := by
    intro hd; have he := ((b.targetPrime _ (b.targets h.target)).dvd_iff_eq pp.ne_one).mp hd
    exact disjoint_left.mp b.slotsTarget hp (he ▸ b.targets h.target)
  have ht : ¬ p ∣ a.2.1 := by
    rcases pole_cases b h.pole with he | hd
    · rw [he]; exact pp.not_dvd_one
    · intro dvd; have he := ((b.defectPrime _ hd).dvd_iff_eq pp.ne_one).mp dvd
      exact disjoint_left.mp b.slotsDefect hp (he ▸ hd)
  simp [column,pp.dvd_mul,hq,ht]

theorem slots_spec {S : Finset ℕ} {r v : ℕ} (prime : ∀ p ∈ S, p.Prime)
    (many : r ≤ (marks S v).card) (sf : Squarefree v) :
    (slots S r v).length=r ∧ (slots S r v).Pairwise (· > ·) ∧
    (∀ p ∈ slots S r v, p ∈ S ∧ p ∣ v) ∧
    remainder S r v * (slots S r v).prod = v ∧
    (remainder S r v).Coprime (slots S r v).prod := by
  let l := slots S r v
  have mem {p : ℕ} (h : p ∈ l) : p ∈ S ∧ p ∣ v := mem_filter.mp
    ((mem_sort (· ≥ ·)).mp ((List.take_sublist r _).subset h))
  have nodup : l.Nodup := (sort_nodup (marks S v) (· ≥ ·)).sublist (List.take_sublist ..)
  have hd : l.prod ∣ v := by
    have hprod : (∏ p ∈ l.toFinset, p) = l.prod := by simpa using List.prod_toFinset id nodup
    rw [← hprod]; exact
      (prod_primes_dvd (s := l.toFinset) v (fun p hp => (prime p (mem (List.mem_toFinset.mp hp)).1).prime)
        fun _ hp => (mem (List.mem_toFinset.mp hp)).2)
  have e := Nat.div_mul_cancel hd
  refine ⟨by simp [slots,Nat.min_eq_left many], ?_,fun _ => mem,e,Nat.coprime_of_squarefree_mul (by change Squarefree (v/l.prod*l.prod); rwa [e])⟩
  exact (sortedGT_sort (marks S v)).pairwise.take

theorem column_factorization (b : Banks T D S Q P) {a : Name} (h : Eligible T D S Q P r a) :
    column a = a.1*(a.2.1*(remainder S r a.2.2 * (slots S r a.2.2).prod)) := by
  rw [(slots_spec b.slotPrime h.many h.sf).2.2.2.1]; rfl

end
end Erdos970.Research.Supply126
