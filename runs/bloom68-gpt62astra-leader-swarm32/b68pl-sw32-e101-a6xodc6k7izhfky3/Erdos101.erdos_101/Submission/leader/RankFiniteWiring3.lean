import Submission.RankLaw27
import Submission.FiniteLinks3

/-! Import and finite-readout checks against the exact staged f253/f322 sources. -/

namespace Erdos101.RankFiniteWiring3
open Erdos101.StationaryLimit27 Erdos101.JumpClock27 Erdos101.PrimaryMarks27 Erdos101.RankLaw27
open Erdos101.HereditaryCut
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

abbrev D := Fin 4 × Bool
abbrev K := Fin 4 × Fin 2
def flip (i : D) : D := (i.1, !i.2)

theorem shift_eq {n : ℕ} (z : Links.Board n) (a : Rank) : Links.shift z a = z + quotient n a := rfl
lemma value_size (o : Option Rank) : value o = Links.size o := by cases o <;> rfl
lemma torusCard (n : ℕ) : Fintype.card (Torus n) = (n+1)*(n+1) := by simp [Torus, ZMod.card]

def mkChart (n : ℕ) (A C : Finset P) (M : Finset L) (site : Fin 4 → L → P) : Chart Unit D K n where
  tag _ := ()
  hot z := if (Links.read n A C M z).isSome then 1 else 0
  edge z i := Links.ref i.2 n A C M (site i.1) z
  raw z k := (Links.read n A C M z).elim 0 fun e =>
    if k.2 = 0 then (site k.1 e).1 else (site k.1 e).2

theorem hot_iff {n : ℕ} {A C : Finset P} {M : Finset L} (site : Fin 4 → L → P) (z : Torus n) :
    (mkChart n A C M site).hot z = 1 ↔ ∃ e ∈ M, Links.cell n A C e = z := by
  classical
  change (if (Links.read n A C M z).isSome then (1 : Fin 2) else 0) = 1 ↔ _
  unfold Links.read
  by_cases h : ∃ e ∈ M, Links.cell n A C e = z
  · rw [dif_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [dif_neg h]; exact ⟨fun hh => (zero_ne_one (show (0 : Fin 2) = 1 from hh)).elim, fun hh => (h hh).elim⟩

theorem cell_eq_quotient (n : ℕ) (A C : Finset P) (e : L) :
    Links.cell n A C e = quotient n ((rank A e : ℤ), (rank C e : ℤ)) := by
  ext <;> simp [Links.cell, quotient]

-- Show f315 readout gives the expected raw value at the torus cell.
theorem raw_at_cell {n : ℕ} {A C : Finset P} {M : Finset L} (site : Fin 4 → L → P)
    (hinj : Set.InjOn (Links.cell n A C) ↑M) {e : L} (he : e ∈ M) (i : Fin 4) (b : Fin 2) :
    (mkChart n A C M site).raw (Links.cell n A C e) (i,b) =
    if b = 0 then (site i e).1 else (site i e).2 := by
  simp only [mkChart, (Links.read_spec hinj).mpr ⟨he, rfl⟩, Option.elim_some]

-- Both directional budgets checked with f315's unpadded n = S.card.
theorem value_bound (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (hinj : Set.InjOn (Links.cell S.card A C) ↑M) (site : Fin 4 → L → P)
    (pick : ∀ i e, e ∈ M → site i e ∈ S ∧ On (site i e) e) (i : D) :
    ∑ z, value ((mkChart S.card A C M site).edge z i) ≤ 4 * Fintype.card (Torus S.card) := by
  rcases i with ⟨i,b⟩
  have h := Links.array_lengths S A C hA hC M hinj (site i) (pick i)
  apply le_trans _ (h.trans ?_)
  · apply Finset.sum_le_sum; intro z _
    simp only [mkChart, value_size]
    cases b <;> omega
  · rw [torusCard, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

theorem missing_bound (S A C : Finset P) (M : Finset L) (hinj : Set.InjOn (Links.cell S.card A C) ↑M)
    (site : Fin 4 → L → P) (pick : ∀ i e, e ∈ M → site i e ∈ S ∧ On (site i e) e) (i : D) :
    Nat.card {z // (mkChart S.card A C M site).hot z = 1 ∧ (mkChart S.card A C M site).edge z i = none} ≤
      2 * S.card := by
  classical
  rcases i with ⟨i,b⟩
  have h := Links.array_failures S A C M hinj (site i) (pick i)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  apply le_trans _ h
  apply Finset.sum_le_sum; intro z _
  cases hr : Links.read S.card A C M z <;>
    cases hf : Links.ref false S.card A C M (site i) z <;>
    cases ht : Links.ref true S.card A C M (site i) z <;>
    cases b <;> simp [mkChart, hr, hf, ht]

-- Padding the *torus* need not pad the real chart. Enlarge the ambient bounding set only in the proof.
theorem padded_bounds {n : ℕ} (S A C : Finset P) (hn : S.card ≤ n) (hA : A ⊆ S) (hC : C ⊆ S)
    (M : Finset L) (sep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1) (meet : ∀ e ∈ M, hits A e ∧ hits C e)
    (site : Fin 4 → L → P) (pick : ∀ i e, e ∈ M → site i e ∈ S ∧ On (site i e) e) :
    Set.InjOn (Links.cell n A C) ↑M ∧
    (∀ i : D, ∑ z, value ((mkChart n A C M site).edge z i) ≤ 4 * Fintype.card (Torus n)) ∧
    ∀ i : D, Nat.card {z // (mkChart n A C M site).hot z = 1 ∧ (mkChart n A C M site).edge z i = none} ≤ 2*n := by
  obtain ⟨T, hST, hT⟩ := Infinite.exists_superset_card_eq S n hn
  subst n
  have hinj := Links.cell_inj T A C (hA.trans hST) (hC.trans hST) M sep meet
  have pickT i e (he : e ∈ M) : site i e ∈ T ∧ On (site i e) e := ⟨hST (pick i e he).1,(pick i e he).2⟩
  exact ⟨hinj,value_bound T A C (hA.trans hST) (hC.trans hST) M hinj site pickT,missing_bound T A C M hinj site pickT⟩

-- This also works at a padded period n: all true roots are counted with multiplicity one.
theorem hot_count {n : ℕ} {A C : Finset P} {M : Finset L} (site : Fin 4 → L → P)
    (hinj : Set.InjOn (Links.cell n A C) ↑M) : Nat.card {z // (mkChart n A C M site).hot z = 1} = M.card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  calc
    _ = ∑ z : Torus n, (Links.read n A C M z).elim 0 (fun _ => 1) := by
      apply Finset.sum_congr rfl; intro z _
      cases hr : Links.read n A C M z <;> simp [mkChart,hr]
    _ = M.card := by simpa using Links.read_sum hinj (fun _ => 1)

-- The forward half of f315's ref_inverse fits f322's displacement convention definitionally.
theorem forward_inverse {n : ℕ} {A C : Finset P} {M : Finset L} (site : Fin 4 → L → P)
    (hinj : Set.InjOn (Links.cell n A C) ↑M) (i : Fin 4)
    (hu : ∀ e ∈ M, ∀ f ∈ M, On (site i e) f → site i f = site i e)
    (z : Torus n) (a : Rank) (h : (mkChart n A C M site).edge z (i,false) = some a) :
    (mkChart n A C M site).edge (z + quotient n a) (flip (i,false)) = some (-a) :=
  Links.ref_inverse hinj (site i) hu h

-- Also check the *two* orientations and the carried raw coordinate. ref_inverse alone is forward-only.
def hop (b : Bool) (M : Finset L) (p : P) (e : L) :=
  if b then Links.prev M p e else Links.next M p e

private theorem hop_back {b : Bool} {M : Finset L} {p : P} {e f : L} :
    hop b M p e = some f ↔ hop (!b) M p f = some e := by
  cases b
  · exact Links.reciprocal
  · exact Links.reciprocal.symm

private theorem hop_origin {b : Bool} {M : Finset L} {p : P} {e f : L}
    (h : hop b M p e = some f) : e ∈ M ∧ On p e := by
  by_contra hn
  cases b <;> simp [hop,Links.next,Links.prev,hn] at h

theorem step_reads {n : ℕ} {A C : Finset P} {M : Finset L} (site : L → P)
    (hinj : Set.InjOn (Links.cell n A C) ↑M)
    (hu : ∀ e ∈ M, ∀ f ∈ M, On (site e) f → site f = site e)
    {b : Bool} {z : Torus n} {a : Rank} (h : Links.ref b n A C M site z = some a) :
    ∃ e f, Links.read n A C M z = some e ∧ Links.read n A C M (z + quotient n a) = some f ∧
      site f = site e ∧ Links.offset A C e f = a ∧ hop b M (site e) e = some f ∧
      Links.ref (!b) n A C M site (z + quotient n a) = some (-a) := by
  classical
  cases he : Links.read n A C M z with
  | none => simp [Links.ref,he] at h
  | some e =>
    obtain ⟨hem, hez⟩ := (Links.read_spec hinj).mp he
    have hd : (hop b M (site e) e).bind (fun f => some (Links.offset A C e f)) = some a := by
      cases b <;> simpa [Links.ref, he, hop] using h
    cases hf : hop b M (site e) e with
    | none => rw [hf] at hd; cases hd
    | some f =>
      rw [hf] at hd
      have ha : Links.offset A C e f = a := Option.some_inj.mp hd
      have hb := hop_back.mp hf
      obtain ⟨hfm,hfp⟩ := hop_origin hb
      have hsite := hu e hem f hfm hfp
      have hloc : z + quotient n a = Links.cell n A C f := by rw [← hez, ← ha]; exact Links.add_offset ..
      have hread := (Links.read_spec hinj).mpr ⟨hfm,hloc.symm⟩
      refine ⟨e,f,rfl,hread,hsite,ha,hf,?_⟩
      have hrev : hop (!b) M (site f) f = some e := by rw [hsite]; exact hb
      cases b <;> simp [hop] at hrev <;> simp [Links.ref,hread,hrev] <;> simp [← ha,Links.offset]

theorem edge_fields {n : ℕ} {A C : Finset P} {M : Finset L} (site : Fin 4 → L → P)
    (hinj : Set.InjOn (Links.cell n A C) ↑M)
    (hu : ∀ i e, e ∈ M → ∀ f ∈ M, On (site i e) f → site i f = site i e)
    (z : Torus n) (i : D) (a : Rank) (h : (mkChart n A C M site).edge z i = some a) :
    (mkChart n A C M site).hot (z+quotient n a) = 1 ∧
    (mkChart n A C M site).edge (z+quotient n a) (flip i) = some (-a) ∧
    ∀ k : K, i.1 = k.1 → (mkChart n A C M site).raw z k = (mkChart n A C M site).raw (z+quotient n a) k := by
  obtain ⟨e,f,he,hf,hsite,_,_,hr⟩ := step_reads (site i.1) hinj (hu i.1) h
  refine ⟨by simp [mkChart,hf], hr, ?_⟩
  intro k hk
  simp only [mkChart,he,hf,Option.elim_some,← hk,hsite]

-- Verify prelimit primary sign on the ACTUAL staged finite state: both coordinates can be tested.
theorem raw_diff (side : ℕ → ℕ) (c : (j : ℕ) → Chart Unit D K (side j)) (j : ℕ) (z : Torus (side j))
    (x y : Rank) (k : K) :
    test (0, (MvPolynomial.X (x,k) - .X (y,k))) (states side c j z) = 0 ↔
      (c j).raw (z + quotient _ x) k = (c j).raw (z + quotient _ y) k := by
  simp [test, states, periodic, enrich, rooted, quotient_zero, sub_eq_zero]

theorem finite_step_iff (side : ℕ → ℕ) (c : (j : ℕ) → Chart Unit D K (side j)) (j : ℕ) (z : Torus (side j))
    (x : Rank) (i : D) (a : Rank) : (ptr (states side c j z) x i).2.2 a = 1 ↔ (c j).edge (z + quotient _ x) i = some a := by
  rw [ptr_states, step_bit]; exact eq_comm

-- Convert the natural endpoint bound into exactly the ENNReal `hmiss` denominator of f322.
lemma sparse_ratio (side bad : ℕ → ℕ) (hs : Tendsto side atTop atTop) (B : ℕ)
    (bound : ∀ j, bad j ≤ B * (side j + 1)) :
    Tendsto (fun j => (bad j : ℝ≥0∞) / Fintype.card (Torus (side j))) atTop (𝓝 0) := by
  have hs' : Tendsto (fun j => side j + 1) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_succ _) hs
  have ht := ENNReal.Tendsto.div (tendsto_const_nhds (x := (B : ℝ≥0∞))) (Or.inr ENNReal.top_ne_zero)
    (ENNReal.tendsto_nat_nhds_top.comp hs') (Or.inr (ENNReal.natCast_ne_top B))
  simp only [ENNReal.div_top] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro j
  change (bad j : ℝ≥0∞) / Fintype.card (Torus (side j)) ≤ (B : ℝ≥0∞) / (↑(side j + 1 : ℕ) : ℝ≥0∞)
  rw [torusCard]
  apply (ENNReal.div_le_div_right (Nat.cast_le.mpr (bound j)) _).trans
  push_cast
  exact le_of_eq (ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness))

-- Check the complete decoded and raw law applications for the intended role, sign, and scalar indices.
variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart Unit D K (side j))
theorem apply_decoded (hs : Tendsto side atTop atTop)
    (hr : ∀ j z i a, (c j).edge z i = some a → (c j).hot (z + quotient _ a) = 1 ∧
      (c j).edge (z + quotient _ a) (flip i) = some (-a))
    (B : ℕ) (hm : ∀ j (i : D), Nat.card {z // (c j).hot z = 1 ∧ (c j).edge z i = none} ≤ B * (side j + 1))
    (C : ℕ) (ht : ∀ j (i : D), ∑ z, value ((c j).edge z i) ≤ C * Fintype.card (Torus (side j))) :
    ∀ᵐ ω ∂(μ side c : Measure (World Unit D K)), ∀ g i, tagHot ω g = 1 →
      tagHot ω (g + go ω g i) = 1 ∧ go ω (g + go ω g i) (flip i) = -go ω g i :=
  (decoded_reciprocal side c hs flip hr (fun i => sparse_ratio side _ hs B (fun j => hm j i)) C ht).2

theorem apply_carries (hs : Tendsto side atTop atTop)
    (hraw : ∀ j z (i : D) a (k : K), (c j).edge z i = some a → i.1 = k.1 →
      (c j).raw z k = (c j).raw (z + quotient _ a) k) :
    ∀ᵐ ω ∂(μ side c : Measure (World Unit D K)), ∀ g (i : D) a (k : K), (ptr ω g i).2.2 a = 1 → i.1 = k.1 →
      test (g, (MvPolynomial.X (0,k) - .X (a,k))) ω = 0 :=
  carries side c hs (fun i k => i.1 = k.1) hraw

end
end Erdos101.RankFiniteWiring3
