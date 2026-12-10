import Submission.PrepPorts
import Submission.PrepScheme

/-! At each site, turn from the incoming port of one pair to the outgoing
port of the *next* pair. No cyclic shift is made at the ends of a list. -/

namespace EG.Prep
open Function Finset
variable {I V : Type*}

namespace Ports

/-- A turn always advances by one block, hence strictly increases the port number. -/
def Turn (P : Ports I V) (i j : I) := P.site i = P.site j ∧ P.num i / 2 + 1 = P.num j / 2

theorem Turn.lt {P : Ports I V} {i j} (h : P.Turn i j) : P.num i < P.num j := by
  have := h.2; omega

private theorem find_color (P : Ports I V) {c : I → Bool} (hb : P.Balanced c) (v : V) (b : ℕ)
    (hf : 2 * b + 1 < P.size v) (s : Bool) :
    ∃ i, P.site i = v ∧ P.num i / 2 = b ∧ c i = s := by
  let i := P.atNum v (2 * b) (by omega)
  let j := P.atNum v (2 * b + 1) hf
  have h1 : P.num i = 2 * b := P.num_atNum ..
  have h2 : P.num j = 2 * b + 1 := P.num_atNum ..
  have v1 : P.site i = v := P.site_atNum ..
  have v2 : P.site j = v := P.site_atNum ..
  have hc : c i ≠ c j := by
    intro he; have hij := hb (v1.trans v2.symm) (by omega) he
    have := congrArg P.num hij; omega
  by_cases he : c i = s
  · exact ⟨i, v1, by omega, he⟩
  · exact ⟨j, v2, by omega, by cases hi : c i <;> cases hj : c j <;> cases s <;> simp_all⟩

end Ports

/-- The color is the shore of the tail. Turn at the other shore. -/
def Follow (P : Bool → Ports I V) (c : I → Bool) (i j : I) :=
  c j = !(c i) ∧ (P (c j)).Turn i j

namespace Follow
variable {P : Bool → Ports I V} {c : I → Bool} (hb : ∀ s, (P s).Balanced c)

include hb

theorem next_unique {i j k : I} (h : Follow P c i j) (h' : Follow P c i k) : j = k := by
  have hc := h.1.trans h'.1.symm
  have ht := h.2
  rw [hc] at ht
  exact hb _ (ht.1.symm.trans h'.2.1) (ht.2.symm.trans h'.2.2) hc

theorem prev_unique {i j k : I} (h : Follow P c i k) (h' : Follow P c j k) : i = j := by
  have he := h.1.symm.trans h'.1
  exact hb _ (h.2.1.trans h'.2.1.symm) (by have := h.2.2; have := h'.2.2; omega)
    (by simpa only [Bool.not_not] using congrArg Bool.not he)

private theorem start_num {i : I} (hs : Start (Follow P c) i) : (P (c i)).num i < 2 := by
  let Q := P (c i)
  change Q.num i < 2
  by_contra! hh
  have hn := Q.num_lt i
  obtain ⟨j, hv, hj, hc⟩ := Q.find_color (hb _) (Q.site i) (Q.num i / 2 - 1) (by omega) (!(c i))
  apply hs j; refine ⟨?_, hv, ?_⟩
  · rw [hc, Bool.not_not]
  · change Q.num j / 2 + 1 = Q.num i / 2; omega

private theorem stop_num {i : I} (hs : Stop (Follow P c) i) :
    (P (!(c i))).size ((P (!(c i))).site i) - 1 - (P (!(c i))).num i < 4 := by
  let Q := P (!(c i))
  change Q.size (Q.site i) - 1 - Q.num i < 4
  by_contra! hh
  obtain ⟨j, hv, hj, hc⟩ := Q.find_color (hb _) (Q.site i) (Q.num i / 2 + 1) (by omega) (!(c i))
  apply hs j; refine ⟨hc, ?_⟩
  rw [hc]; exact ⟨hv.symm, hj.symm⟩

omit hb in
/-- Count ports by shore and their offset from the indicated end of the list. -/
private theorem count_slots (P : Bool → Ports I V) (s : I → Bool) (S : Finset I) (v : V)
    (rev : Bool) (hv : ∀ i ∈ S, (P (s i)).site i = v)
    (hn : ∀ i ∈ S, (if rev then (P (s i)).size v - 1 - (P (s i)).num i else (P (s i)).num i) < 4) :
    S.card ≤ 8 := by
  classical
  let k (i : I) := if rev then (P (s i)).size v - 1 - (P (s i)).num i else (P (s i)).num i
  have h : S.card ≤ ((univ : Finset Bool) ×ˢ range 4).card := by
    apply card_le_card_of_injOn (fun i => (s i, k i))
    · intro i hi; exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (hn i hi)⟩
    · intro i hi j hj he
      have hs : s i = s j := (Prod.mk.inj he).1
      have hk : k i = k j := (Prod.mk.inj he).2
      have vi := hv i hi; have vj := hv j hj
      have t1 := (P (s i)).num_lt i; have t2 := (P (s j)).num_lt j
      rw [vi] at t1; rw [vj] at t2
      dsimp only [k] at hk
      rw [hs] at vi t1 hk
      exact (P (s j)).ext_port (vi.trans vj.symm) (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> omega)
  simpa using h

open scoped Classical in
theorem start_bound [Fintype I] (v : V) :
    (univ.filter fun i => Start (Follow P c) i ∧ (P (c i)).site i = v).card ≤ 8 := by
  classical
  apply count_slots P c _ v false (fun _ h => (mem_filter.mp h).2.2)
  intro i h
  have := start_num hb (mem_filter.mp h).2.1
  simpa only [Bool.false_eq_true, ↓reduceIte] using (show (P (c i)).num i < 4 by omega)

open scoped Classical in
theorem stop_bound [Fintype I] (v : V) :
    (univ.filter fun i => Stop (Follow P c) i ∧ (P (!(c i))).site i = v).card ≤ 8 := by
  classical
  apply count_slots P (fun i => !(c i)) _ v true (fun _ h => (mem_filter.mp h).2.2)
  intro i h
  obtain ⟨hp, hv⟩ := (mem_filter.mp h).2
  simpa only [hv, ↓reduceIte] using stop_num hb hp

end Follow
end EG.Prep
