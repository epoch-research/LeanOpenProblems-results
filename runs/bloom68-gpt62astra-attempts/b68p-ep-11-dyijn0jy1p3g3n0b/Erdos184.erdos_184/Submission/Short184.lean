import Submission.Short184Matching
import Submission.Trim184Colors
import Submission.Cover184Words

/-! # Short-path cleanup of unused link edges

Start with a single path partition in each of the three index graphs. Chop at
`t²` edges, trim boundary vertices, and match disjoint short strands within
ordered types. The residue and the trim edges are spent as single edges; the
remaining edges are exactly the raw edges of the ready jobs. All constants
are absolute, including the cutoff `s ≥ 2`.
-/

namespace EG184.Routing

universe u v

open ShortPaths

set_option exponentiation.threshold 1001 in
private theorem short_load_budget {s t : ℕ} (hs : 2 ≤ s) (ht : t ≤ s^2) :
    2 * s^778 * t^2 ≤ s^790 := calc
  _ ≤ s^1 * s^778 * (s^2)^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by simpa using hs))
    (Nat.pow_le_pow_left ht 2)
  _ = s^783 := by rw [← pow_mul, ← pow_add, ← pow_add]
  _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

set_option exponentiation.threshold 1001 in
private theorem short_waste_budget {s t : ℕ} (hs : 2 ≤ s) (ht : t ≤ s^2) (hL : 0 < t^2) :
    (3 * t^2) * ((t^2 + 1) * (2 * s^778 * t^2)) * t^2 ≤ s^1000 := by
  have hplus : t^2 + 1 ≤ 2 * t^2 := by omega
  have hcoeff : 12 ≤ s^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left hs 4)
  calc
    _ ≤ (3 * t^2) * ((2 * t^2) * (2 * s^778 * t^2)) * t^2 := by gcongr
    _ = 12 * s^778 * t^8 := by ring
    _ ≤ s^4 * s^778 * (s^2)^8 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) (Nat.pow_le_pow_left ht 8)
    _ = s^798 := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

open scoped Classical in
/-- Explicit cleanup with the sharper chunk and piece budgets. Only the lower
size bound is needed, and the ambient vertex type need not be finite. -/
theorem short_cleanup_of_large {s : ℕ} (hs : 2 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (J : Finset (Sym2 V)) (C : I → Finset V) (lab : V → Label)
    (hlo : s^1000 ≤ U.card) (ht : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hJ : proper J) (hU : supported J U)
    (hcover : ∀ e ∈ J, ∃ x ∈ e, x ∈ scope C)
    (hcard : J.card ≤ 2 * (4096 * U.card) * (Fintype.card I)^2)
    (hdeg : ∀ v, (adj J v).card ≤ 2 * s^778 * (Fintype.card I)^2) :
    ∃ (jobs : Multiset (Job I V)) (Z : Multiset (List V)), labor jobs + wordSum Z = J.val ∧
      (∀ j ∈ jobs, Ready C lab j) ∧ jobs.card ≤ 8195 * U.card ∧
      (∀ v, (bills jobs).count v ≤ s^790) ∧ (∀ p ∈ Z, good p) ∧ Z.card ≤ 16391 * U.card := by
  let L := (Fintype.card I)^2
  change J.card ≤ 2 * (4096 * U.card) * L at hcard
  by_cases hzero : L = 0
  · have hempty : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa only [hzero, mul_zero] using hcard))
    subst J
    exact ⟨0,0,rfl,by simp,by simp,by simp [bills],by simp,by simp⟩
  have hL : 0 < L := Nat.pos_of_ne_zero hzero
  obtain ⟨P,heP,hp,np⟩ := exists_colored_paths J U lab hJ hU
  obtain ⟨Q,heQ,hq,nq⟩ := chop J lab L hL P hp
  have chunks : Q.card ≤ 8195 * U.card := by
    apply Nat.le_of_mul_le_mul_right _ hL
    calc
      Q.card * L ≤ J.card + P.card * L := by rwa [heP] at nq
      _ ≤ 2 * (4096 * U.card) * L + (3 * U.card) * L := Nat.add_le_add hcard (Nat.mul_le_mul_right L np)
      _ = (8195 * U.card) * L := by ring
  obtain ⟨T,B,heT,hT,nT,nB⟩ := trim_chunks J (scope C) lab L Q hcover hq
  obtain ⟨A,heA,ha,nA⟩ := annotate C lab J L T hT
  have total : raws A + B = J.val := by rw [heA, heT, heQ, heP]
  have degree (v : V) : visits A v ≤ (adj J v).card := visits_le_degree hJ (le_self_add.trans_eq total) v
  have hv := fun p hm ↦ (ha p hm).1
  obtain ⟨K,R,m⟩ := match_strands C lab hd A hv
  have nr := unmatched_edges R L (2 * s^778 * L) m.blocked
    (fun p hm ↦ (ha p (Multiset.mem_of_le m.sub hm)).2)
    (fun v ↦ (visits_mono m.sub v).trans ((degree v).trans (hdeg v)))
  have waste : (raws R).card ≤ U.card := nr.trans ((short_waste_budget hs ht hL).trans hlo)
  obtain ⟨Z,hZ,hg,nZ⟩ := CoverPacking.singles (raws R + B)
  change wordSum Z = raws R + B at hZ
  refine ⟨K,Z,?_,m.ready,?_,?_,hg,?_⟩
  · rw [hZ, ← add_assoc, m.edges, total]
  · have hn := m.size; omega
  · intro v
    have hb : bills K ≤ ports A := le_self_add.trans_eq m.tips
    exact (Multiset.count_le_of_le v hb).trans <| (ports_le_visits A hv v).trans <|
      (degree v).trans ((hdeg v).trans (short_load_budget hs ht))
  · rw [nZ, Multiset.card_add]; omega

open scoped Classical in
/-- Uniform cleanup interface, with absolute cutoff, job budget, load cap,
and finished-piece budget independent of the number of cores. -/
theorem short_cleanup : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (J : Finset (Sym2 V)) (C : I → Finset V) (lab : V → Label),
    s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) → proper J → supported J U →
    (∀ e ∈ J, ∃ x ∈ e, x ∈ scope C) → J.card ≤ 2 * (4096 * U.card) * (Fintype.card I)^2 →
    (∀ v, (adj J v).card ≤ 2 * s^778 * (Fintype.card I)^2) →
    ∃ (jobs : Multiset (Job I V)) (Z : Multiset (List V)), labor jobs + wordSum Z = J.val ∧
      (∀ j ∈ jobs, Ready C lab j) ∧ jobs.card ≤ 10000 * U.card ∧
      (∀ v, (bills jobs).count v ≤ s^790) ∧ (∀ p ∈ Z, good p) ∧ Z.card ≤ 50000 * U.card := by
  refine ⟨2, ?_⟩
  intro s hs V I inst U J C lab hlo _hhi ht hd _hCU hJ hU hcover hcard hdeg
  obtain ⟨K,Z,he,hr,hk,hb,hg,hz⟩ := short_cleanup_of_large hs U J C lab hlo ht hd hJ hU hcover hcard hdeg
  exact ⟨K,Z,he,hr,by omega,hb,hg,by omega⟩

end EG184.Routing
