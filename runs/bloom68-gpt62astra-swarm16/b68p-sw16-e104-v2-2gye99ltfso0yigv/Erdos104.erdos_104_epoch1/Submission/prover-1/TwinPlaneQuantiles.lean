import Mathlib

/-! # Plane partition: TwinPlaneQuantiles -/
noncomputable section
open Set Finset
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
namespace Erdos104.TwinPlane.Quantiles
variable {X J : Type*}
def rank (s : Finset X) (p : X → ℝ) (a : X) : ℕ := (s.filter (fun z => p z < p a)).card
private theorem mono_rank (s : Finset X) (p : X → ℝ) {a b : X} (h : p a ≤ p b) :
    rank s p a ≤ rank s p b := card_le_card (fun _ hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le h⟩)
private theorem strict_rank (s : Finset X) (p : X → ℝ) {a b : X} (ha : a ∈ s) (h : p a < p b) :
    rank s p a < rank s p b := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    lt_trans (mem_filter.mp hz).2 h⟩)).mpr
  exact ⟨a,mem_filter.mpr ⟨ha,h⟩,fun hh => (lt_irrefl (p a)) (mem_filter.mp hh).2⟩
private theorem rank_lt (s : Finset X) (p : X → ℝ) {a : X} (ha : a ∈ s) : rank s p a < s.card := by
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (filter_subset ..)).mpr ⟨a,ha,by simp⟩
private theorem inj_rank {s : Finset X} {p : X → ℝ} (hi : (s : Set X).InjOn p) :
    (s : Set X).InjOn (rank s p) := by
  intro a ha b hb heq
  apply hi ha hb
  rcases lt_trichotomy (p a) (p b) with h | h | h
  · exact ((strict_rank s p ha h).ne heq).elim
  · exact h
  · exact ((strict_rank s p hb h).ne heq.symm).elim
theorem image_rank {s : Finset X} {p : X → ℝ} (hi : (s : Set X).InjOn p) :
    s.image (rank s p) = range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr; obtain ⟨a,ha,rfl⟩ := mem_image.mp hr; exact mem_range.mpr (rank_lt s p ha)
  · simp [card_image_of_injOn (inj_rank hi)]
def fiber (A : Finset X) (code : X → J) (i : J) : Finset X := A.filter (fun x => code x = i)
def pos (A : Finset X) (code : X → J) (p : X → ℝ) (a : X) : ℕ := rank (fiber A code (code a)) p a
def name (A : Finset X) (code : X → J) (p : X → ℝ) (K : ℕ) (a : X) : J × ℕ :=
  (code a,pos A code p a / K)
def cuts (A : Finset X) (code : X → J) (p : X → ℝ) (K : ℕ) : Finset X :=
  A.filter (fun a => pos A code p a % K = 0)
private theorem fiber_mem {A : Finset X} {code : X → J} {a : X} (ha : a ∈ A) :
    a ∈ fiber A code (code a) := mem_filter.mpr ⟨ha,rfl⟩
private theorem pos_inj {A : Finset X} {code : X → J} {p : X → ℝ} {i : J}
    (hi : (fiber A code i : Set X).InjOn p) : (fiber A code i : Set X).InjOn (pos A code p) := by
  intro a ha b hb h
  have h' : rank (fiber A code i) p a = rank (fiber A code i) p b := by
    simpa only [pos, (mem_filter.mp ha).2,(mem_filter.mp hb).2] using h
  exact inj_rank hi ha hb h'
private theorem inj_fiber_of_hit {A : Finset X} {code : X → J} {p : X → ℝ} {i : J} {a : X}
    (hi : ∀ j ∈ A.image code, (fiber A code j : Set X).InjOn p) (ha : a ∈ fiber A code i) :
    (fiber A code i : Set X).InjOn p := hi i (mem_image.mpr ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
theorem capacity (A : Finset X) (code : X → J) (p : X → ℝ) {K : ℕ} (hK : 0 < K)
    (hi : ∀ i ∈ A.image code, (fiber A code i : Set X).InjOn p) (u : J × ℕ) :
    (A.filter (fun a => name A code p K a = u)).card ≤ K := by
  let s := A.filter (fun a => name A code p K a = u)
  have hin {a : X} (ha : a ∈ s) : a ∈ fiber A code u.1 :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,congrArg Prod.fst (mem_filter.mp ha).2⟩
  have hj {a : X} (ha : a ∈ s) : pos A code p a / K = u.2 := congrArg Prod.snd (mem_filter.mp ha).2
  have h := card_le_card_of_injOn (s := s) (t := range K) (fun a => pos A code p a % K)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hK)) (by
      intro a ha b hb he
      apply pos_inj (inj_fiber_of_hit hi (hin ha)) (hin ha) (hin hb)
      have eqdiv := (hj ha).trans (hj hb).symm
      have h₁ := Nat.div_add_mod (pos A code p a) K
      have h₂ := Nat.div_add_mod (pos A code p b) K
      change pos A code p a % K = pos A code p b % K at he
      rw [eqdiv, he] at h₁
      exact h₁.symm.trans h₂)
  simpa [s] using h
private theorem first_of_bin {A : Finset X} {code : X → J} {p : X → ℝ} {K : ℕ} (_hK : 0 < K)
    (hi : ∀ i ∈ A.image code, (fiber A code i : Set X).InjOn p) {b : X} (hb : b ∈ A) :
    ∃ t ∈ cuts A code p K, code t = code b ∧ pos A code p t = (pos A code p b / K)*K := by
  let S := fiber A code (code b)
  have hbS : b ∈ S := fiber_mem hb
  have h := (Nat.div_mul_le_self (pos A code p b) K).trans_lt (rank_lt S p hbS)
  have hmem : (pos A code p b / K)*K ∈ S.image (rank S p) := by
    rw [image_rank (inj_fiber_of_hit hi hbS)]
    exact mem_range.mpr h
  obtain ⟨t,ht,hr⟩ := mem_image.mp hmem
  have he := (mem_filter.mp ht).2
  have he' : pos A code p t = (pos A code p b / K)*K := by simpa only [pos,he] using hr
  exact ⟨t,mem_filter.mpr ⟨(mem_filter.mp ht).1,by rw [he']; simp⟩,he,he'⟩
theorem image_cuts (A : Finset X) (code : X → J) (p : X → ℝ) {K : ℕ} (hK : 0 < K)
    (hi : ∀ i ∈ A.image code, (fiber A code i : Set X).InjOn p) :
    (cuts A code p K).image (name A code p K) = A.image (name A code p K) := by
  apply Finset.Subset.antisymm (Finset.image_subset_image (filter_subset ..))
  intro l hl
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hl
  obtain ⟨t,ht,he,hr⟩ := first_of_bin hK hi hb
  exact mem_image.mpr ⟨t,ht,Prod.ext he (by simp [name,hr,Nat.mul_div_cancel _ hK])⟩
theorem cut_count (A : Finset X) (code : X → J) (p : X → ℝ) {K : ℕ} (hK : 0 < K)
    (hi : ∀ i ∈ A.image code, (fiber A code i : Set X).InjOn p) :
    (cuts A code p K).card ≤ (A.image code).card + A.card / K := by
  let T := cuts A code p K
  let I := A.image code
  have hU (i) (hm : i ∈ I) : ((T.filter (fun a => code a = i)).card)*K ≤
      K + (fiber A code i).card := by
    let s := T.filter (fun a => code a = i)
    have hs {a} (ha : a ∈ s) : a ∈ fiber A code i :=
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    have hr {a} (ha : a ∈ s) : rank (fiber A code i) p a = pos A code p a := by
      simp [pos,(mem_filter.mp ha).2]
    have h₁ := card_le_card_of_injOn (s := s) (t := range ((fiber A code i).card / K + 1))
      (fun a => pos A code p a / K) (fun a ha => mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hr ha ▸ (rank_lt _ p (hs ha)).le)))) (by
      intro a ha b hb hab
      apply pos_inj (hi i hm) (hs ha) (hs hb)
      change pos A code p a / K = pos A code p b / K at hab
      have h₂ := Nat.div_add_mod (pos A code p a) K
      have h₃ := Nat.div_add_mod (pos A code p b) K
      have ha0 : pos A code p a % K=0 := (mem_filter.mp (mem_filter.mp ha).1).2
      have hb0 : pos A code p b % K=0 := (mem_filter.mp (mem_filter.mp hb).1).2
      rw [ha0,hab] at h₂; rw [hb0] at h₃
      exact h₂.symm.trans h₃)
    rw [card_range] at h₁
    have hb := Nat.mul_le_mul_right K h₁
    rw [Nat.add_mul, one_mul] at hb
    exact hb.trans (by have := Nat.div_mul_le_self (fiber A code i).card K; omega)
  have hT : T.card = ∑ i ∈ I, (T.filter (fun z => code z = i)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem code (mem_filter.mp ha).1)
  have hA : A.card = ∑ i ∈ I, (fiber A code i).card := card_eq_sum_card_image code A
  have hs := Finset.sum_le_sum hU
  rw [← Finset.sum_mul, ← hT, Finset.sum_add_distrib, ← hA] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  change T.card ≤ I.card + A.card/K
  apply Nat.sub_le_iff_le_add'.mp
  rw [Nat.le_div_iff_mul_le hK, Nat.sub_mul]
  exact Nat.sub_le_iff_le_add'.mpr hs
theorem stays [TopologicalSpace X] (A : Finset X) (code : X → J) (p : X → ℝ) {K : ℕ} (hK : 0 < K)
    (hi : ∀ i ∈ A.image code, ({z | code z = i} : Set X).InjOn p)
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) {V : Set X} (hv : IsPreconnected V) (hp : ContinuousOn p V)
    (hva : a ∈ V) (hvb : b ∈ V) (hcode : ∀ z ∈ V, code z = code a)
    (hcuts : ∀ z ∈ V, z ∉ cuts A code p K) : name A code p K a = name A code p K b := by
  have hf (i) (h : i ∈ A.image code) : (fiber A code i : Set X).InjOn p :=
    (hi i h).mono (fun _ hs => (mem_filter.mp hs).2)
  have no {u v : X} (huA : u ∈ A) (hvA : v ∈ A) (huV : u ∈ V) (hvV : v ∈ V)
      (hdiv : pos A code p u / K < pos A code p v / K) : False := by
    have eu := hcode u huV; have ev := hcode v hvV
    have huv := eu.trans ev.symm
    let S := fiber A code (code v)
    have huS : u ∈ S := mem_filter.mpr ⟨huA,huv⟩
    have hvS : v ∈ S := fiber_mem hvA
    obtain ⟨t,ht,he,hr⟩ := first_of_bin hK hf hvA
    have htS : t ∈ S := mem_filter.mpr ⟨(mem_filter.mp ht).1,he⟩
    have hr₁ : rank S p u < rank S p t := by
      have hh := (Nat.div_lt_iff_lt_mul hK).mp hdiv
      simpa only [pos,huv,he,S] using hh.trans_eq hr.symm
    have hr₂ : rank S p t ≤ rank S p v := by
      simpa only [pos,he,S] using hr.trans_le (Nat.div_mul_le_self (pos A code p v) K)
    have hpt : p u ≤ p t := le_of_not_gt (fun h => hr₁.not_ge (mono_rank S p h.le))
    have htv : p t ≤ p v := le_of_not_gt (fun h => hr₂.not_gt (strict_rank S p hvS h))
    obtain ⟨z,hz,hpz⟩ := hv.intermediate_value huV hvV hp (show p t ∈ Icc (p u) (p v) from ⟨hpt,htv⟩)
    have hzt : z = t := hi (code v) (mem_image_of_mem _ hvA) ((hcode z hz).trans ev.symm) he hpz
    exact hcuts z hz (hzt ▸ ht)
  refine Prod.ext (hcode b hvb).symm ?_
  exact le_antisymm (le_of_not_gt (no hb ha hvb hva)) (le_of_not_gt (no ha hb hva hvb))
end Erdos104.TwinPlane.Quantiles
