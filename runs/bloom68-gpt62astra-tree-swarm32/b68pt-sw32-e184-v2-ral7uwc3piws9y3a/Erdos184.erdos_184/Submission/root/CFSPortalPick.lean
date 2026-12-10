import Submission.CFSPickPower
import Submission.CFSPortalDefs

/-! # Low incidence portal choice for balanced cluster-pair color classes -/

namespace Erdos184.CFS
open Finset SimpleGraph EG184 Filter
open scoped Classical
universe u

private theorem unique_pair_color : ∀ a b x y : Fin 5,
    ((x = a + 1 ∧ y = a + 2) ∨ (x = a + 2 ∧ y = a + 1)) →
    ((x = b + 1 ∧ y = b + 2) ∨ (x = b + 2 ∧ y = b + 1)) → a = b := by decide

private theorem key_unique {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (bad : Finset V) (col : V → Fin 5) (cl : V → Fin k) {a b : PortalKey k}
    {z : V × V} (h₁ : z ∈ portalOptions G bad col cl a)
    (h₂ : z ∈ portalOptions G bad col cl b) : a = b := by
  obtain ⟨hp, hc⟩ := mem_filter.mp h₁
  obtain ⟨hp', hc'⟩ := mem_filter.mp h₂
  obtain ⟨_, hx, hy, _⟩ := (mem_filter.mp hp).2
  obtain ⟨_, hx', hy', _⟩ := (mem_filter.mp hp').2
  exact Prod.ext (unique_pair_color _ _ _ _ hc hc') (Prod.ext (hx.symm.trans hx') (hy.symm.trans hy'))

private theorem eventual_portal_jobs :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ (n:ℝ) ^ (5/1000:ℝ) →
      (5 : ℝ) * (k*k) * (12*n) ≤ (n:ℝ) ^ (1.02:ℝ) := by
  have h := (tendsto_rpow_atTop (y := (1/100:ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (60:ℝ)), eventually_ge_atTop 1]
    with n hb h1
  change 60 ≤ (n:ℝ) ^ (1/100:ℝ) at hb
  intro k hk
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ = 60 * (n:ℝ) ^ (1:ℝ) * k * k := by rw [Real.rpow_one]; ring
    _ ≤ (n:ℝ) ^ (1/100:ℝ) * (n:ℝ) ^ (1:ℝ) * (n:ℝ) ^ (5/1000:ℝ) *
        (n:ℝ) ^ (5/1000:ℝ) := by gcongr
    _ = _ := by simp only [← Real.rpow_add hn]; norm_num

private theorem count_jobs_of_kind {A : Type*} [Fintype A] (p : A → ℕ) (a : A) :
    (univ.filter (fun x : (j : A) × Fin (p j) ↦ x.1 = a)).card = p a := by
  classical
  rw [Finset.card_filter, Fintype.sum_sigma]
  calc
    _ = ∑ j : A, (if j = a then p j else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j = a <;> simp [hj]
    _ = p a := by simp


theorem exists_portal_space :
    ∃ N0 : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {k : ℕ} (cl : V → Fin k), N0 ≤ Fintype.card V →
      (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5/1000:ℝ) →
      ∀ (bad : Finset V) (col : V → Fin 5),
      (∀ i j v, ⌈(Fintype.card V : ℝ) ^ (7/10:ℝ)⌉₊ *
        ((portalPairs G bad cl i j).filter (fun z ↦ z.1 = v ∨ z.2 = v)).card ≤
        (portalPairs G bad cl i j).card) →
      (∀ a, 100 * (monoPairs G bad col cl a).card ≤ 5 * (portalPairs G bad cl a.2.1 a.2.2).card) →
      (∀ a, 7 * (portalPairs G bad cl a.2.1 a.2.2).card ≤ 100 * (portalOptions G bad col cl a).card) →
      Nonempty (PortalSpace G bad col cl ⌈(Fintype.card V : ℝ) ^ (45/100:ℝ)⌉₊) := by
  classical
  obtain ⟨N0,h0⟩ := Filter.eventually_atTop.mp
    (eventual_placeholder_room.and (eventual_portal_jobs.and (eventually_ge_atTop 1)))
  refine ⟨N0, ?_⟩
  intro V _ instV G k cl hn hk bad col hinc hmono hcap
  have hinst : instV = Classical.decEq V := Subsingleton.elim _ _
  subst instV
  let : DecidableEq (PortalKey k) := Classical.decEq _
  let : DecidableEq (V × V) := Classical.decEq _
  let n := Fintype.card V
  obtain ⟨hroom, hjobs, h1⟩ := h0 n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let E (a : PortalKey k) := portalPairs G bad cl a.2.1 a.2.2
  let C (a : PortalKey k) := portalOptions G bad col cl a
  let p (a : PortalKey k) := min (12*n) (monoPairs G bad col cl a).card
  let jobs : Finset ((a : PortalKey k) × Fin (p a)) := univ
  let D := ⌈(n : ℝ) ^ (7/10:ℝ)⌉₊
  let Δ (a : PortalKey k) := (E a).card / D
  let L := ⌈(n : ℝ) ^ (45/100:ℝ)⌉₊
  let ends (z : V × V) : Finset V := {z.1, z.2}
  have hdpos : 0 < D := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hL : 0 < L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hD (a : PortalKey k) : ⌈(n : ℝ) ^ (0.7:ℝ)⌉₊ * Δ a ≤ (E a).card := by
    simpa only [Δ, D, show (7/10:ℝ) = 0.7 by norm_num] using Nat.mul_div_le (E a).card D
  have hdeg (a : PortalKey k) (v : V) : ((C a).filter (fun z ↦ v ∈ ends z)).card ≤ Δ a := by
    apply (Nat.le_div_iff_mul_le hdpos).mpr
    rw [mul_comm]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card (show (C a).filter (fun z ↦ v ∈ ends z) ⊆
      (E a).filter (fun z ↦ z.1 = v ∨ z.2 = v) from ?_))) (hinc _ _ v)
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,
      by simpa [ends, eq_comm] using (mem_filter.mp hz).2⟩
  have hc_sub (a : PortalKey k) : C a ⊆ E a := filter_subset _ _
  have hd : Pairwise (fun a b ↦ Disjoint (C a) (C b)) := by
    intro a b hab
    exact disjoint_left.mpr fun z ha hb ↦ hab (key_unique G bad col cl ha hb)
  have hsize : (jobs.card : ℝ) ≤ (n : ℝ) ^ (1.02 : ℝ) := by
    suffices h : jobs.card ≤ 5 * (k*k) * (12*n) by
      exact (by exact_mod_cast h : (jobs.card:ℝ) ≤ (5:ℝ) * (k*k) * (12*n)).trans (hjobs k hk)
    calc
      _ = ∑ j, p j := by simp [jobs]
      _ ≤ ∑ _j : PortalKey k, 12*n := sum_le_sum fun a _ ↦ min_le_left _ _
      _ = _ := by simp [PortalKey]
  have room (i : (a : PortalKey k) × Fin (p a)) (_ : i ∈ jobs) :
      (jobs.filter fun x ↦ x.1 = i.1).card + 2*jobs.card/L * Δ i.1 ≤ (C i.1).card := by
    rw [show (jobs.filter (fun x ↦ x.1 = i.1)).card = p i.1 from by simpa [jobs] using count_jobs_of_kind p i.1]
    have hdem : 100 * p i.1 ≤ 5 * (E i.1).card :=
      le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (hmono _)
    convert hroom hsize (hD i.1) hdem (hcap _) using 1; norm_num [L]
  have hends (a : PortalKey k) (z : V × V) (_ : z ∈ C a) : (ends z).card ≤ 2 := by
    by_cases h : z.1 = z.2 <;> simp [ends, h]
  obtain ⟨S, -, -, hcounts, hload⟩ := exists_placeholder_edges jobs Sigma.fst C ends Δ L
    hd hends hL hdeg room
  let pool (a : PortalKey k) := C a ∩ S
  have hinC {a : PortalKey k} {z : V × V} (h : z ∈ pool a) : z ∈ C a := (mem_inter.mp h).1
  refine ⟨⟨pool, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a z hz
    obtain ⟨_, ho⟩ := mem_filter.mp (hc_sub _ (hinC hz))
    exact ⟨ho.1, ho.2.1, ho.2.2.1⟩
  · intro a z hz
    exact (mem_filter.mp (hc_sub _ (hinC hz))).2.2.2.2
  · intro a z hz
    exact (mem_filter.mp (hinC hz)).2
  · intro a
    rw [show (pool a).card = p a from (hcounts a).trans (count_jobs_of_kind p _)]
  · intro x
    let A := {z : PortalRef pool // z.2.1.1 = x ∨ z.2.1.2 = x}
    let Z := S.filter (fun z ↦ x ∈ ends z)
    let f (t : A) : Z := ⟨t.1.2.1, mem_filter.mpr ⟨(mem_inter.mp t.1.2.2).2,
      by simpa [ends, eq_comm] using t.2⟩⟩
    have finj : Function.Injective f := by
      rintro ⟨⟨a,⟨z,hz⟩⟩,ha⟩ ⟨⟨b,⟨w,hw⟩⟩,hb⟩ heq
      have hzw : z=w := congrArg Subtype.val heq
      subst w
      have hab := key_unique G bad col cl (hinC hz) (hinC hw)
      subst b
      rfl
    have hz : Fintype.card ↥Z = Z.card := Fintype.card_coe Z
    have hh : Z.card ≤ L := hload x
    exact (Fintype.card_le_of_injective f finj).trans (hz.le.trans hh)

end Erdos184.CFS
